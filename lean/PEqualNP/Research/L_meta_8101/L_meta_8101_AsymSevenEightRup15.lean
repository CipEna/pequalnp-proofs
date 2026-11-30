import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup14

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9913 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 379 ∨ v 10 ∨ v 430 ∨ v 429 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b428 : v 428 := u5x3 (d9734 v h) (neg2 b379) b10 b430 b429
  exact u2x2 h.g25.c2234 (neg2 b428) (neg2 b63)

theorem d9915 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 376 ∨ v 10 ∨ v 430 ∨ v 429 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b428 : v 428 := u5x3 (d9735 v h) b376 b10 b430 b429
  exact u2x2 h.g25.c2234 (neg2 b428) (neg2 b63)

theorem d9916 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 380 ∨ v 12 ∨ v 434 ∨ v 433 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b432 : v 432 := u5x3 (d9736 v h) (neg2 b380) b12 b434 b433
  exact u2x2 h.g25.c2244 (neg2 b432) b60

theorem d9917 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 380 ∨ v 12 ∨ v 434 ∨ v 433 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b432 : v 432 := u5x3 (d9736 v h) (neg2 b380) b12 b434 b433
  exact u2x2 h.g25.c2245 (neg2 b432) (neg2 b64)

theorem d9919 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 376 ∨ v 12 ∨ v 434 ∨ v 433 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b432 : v 432 := u5x3 (d9737 v h) b376 b12 b434 b433
  exact u2x2 h.g25.c2245 (neg2 b432) (neg2 b64)

theorem d9920 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 381 ∨ v 438 ∨ v 14 ∨ v 437 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b436 : v 436 := u5x3 (d9738 v h) (neg2 b381) b438 b14 b437
  exact u2x2 h.g25.c2255 (neg2 b436) b60

theorem d9921 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 381 ∨ v 438 ∨ v 14 ∨ v 437 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b436 : v 436 := u5x3 (d9738 v h) (neg2 b381) b438 b14 b437
  exact u2x2 h.g25.c2256 (neg2 b436) (neg2 b65)

theorem d9924 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 382 ∨ v 442 ∨ v 16 ∨ v 441 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b442 : ¬ v 442 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b440 : v 440 := u5x3 (d9740 v h) (neg2 b382) b442 b16 b441
  exact u2x2 h.g25.c2266 (neg2 b440) b60

theorem d9925 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 382 ∨ v 442 ∨ v 16 ∨ v 441 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b442 : ¬ v 442 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b440 : v 440 := u5x3 (d9740 v h) (neg2 b382) b442 b16 b441
  exact u2x2 h.g25.c2267 (neg2 b440) (neg2 b66)

theorem d9927 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 376 ∨ v 442 ∨ v 16 ∨ v 441 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b442 : ¬ v 442 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b440 : v 440 := u5x3 (d9741 v h) b376 b442 b16 b441
  exact u2x2 h.g25.c2267 (neg2 b440) (neg2 b66)

theorem d9928 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 376 ∨ v 453 ∨ v 18 ∨ v 454 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b453 : ¬ v 453 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b452 : v 452 := u5x2 (d9744 v h) (neg2 b376) b453 b18 b454
  exact u2x2 h.g26.c2337 (neg2 b452) b61

theorem d9929 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 376 ∨ v 453 ∨ v 18 ∨ v 454 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b453 : ¬ v 453 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b452 : v 452 := u5x2 (d9744 v h) (neg2 b376) b453 b18 b454
  exact u2x2 h.g26.c2338 (neg2 b452) (neg2 b60)

theorem d9932 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 378 ∨ v 20 ∨ v 457 ∨ v 458 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b456 : v 456 := u5x3 (d9746 v h) (neg2 b378) b20 b457 b458
  exact u2x2 h.g26.c2348 (neg2 b456) b61

theorem d9933 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 378 ∨ v 20 ∨ v 457 ∨ v 458 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b456 : v 456 := u5x3 (d9746 v h) (neg2 b378) b20 b457 b458
  exact u2x2 h.g26.c2349 (neg2 b456) (neg2 b62)

theorem d9935 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 377 ∨ v 20 ∨ v 457 ∨ v 458 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b456 : v 456 := u5x3 (d9747 v h) b377 b20 b457 b458
  exact u2x2 h.g26.c2349 (neg2 b456) (neg2 b62)

theorem d9936 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 379 ∨ v 21 ∨ v 461 ∨ v 462 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b461 : ¬ v 461 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b460 : v 460 := u5x3 (d9748 v h) (neg2 b379) b21 b461 b462
  exact u2x2 h.g27.c2359 (neg2 b460) b61

theorem d9937 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 379 ∨ v 21 ∨ v 461 ∨ v 462 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b461 : ¬ v 461 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b460 : v 460 := u5x3 (d9748 v h) (neg2 b379) b21 b461 b462
  exact u2x2 h.g27.c2360 (neg2 b460) (neg2 b63)

theorem d9939 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 377 ∨ v 21 ∨ v 461 ∨ v 462 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b461 : ¬ v 461 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b460 : v 460 := u5x3 (d9749 v h) b377 b21 b461 b462
  exact u2x2 h.g27.c2360 (neg2 b460) (neg2 b63)

theorem d9940 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 380 ∨ v 22 ∨ v 466 ∨ v 465 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b464 : v 464 := u5x3 (d9750 v h) (neg2 b380) b22 b466 b465
  exact u2x2 h.g27.c2370 (neg2 b464) b61

theorem d9941 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 380 ∨ v 22 ∨ v 466 ∨ v 465 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b464 : v 464 := u5x3 (d9750 v h) (neg2 b380) b22 b466 b465
  exact u2x2 h.g27.c2371 (neg2 b464) (neg2 b64)

theorem d9943 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 377 ∨ v 22 ∨ v 466 ∨ v 465 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b464 : v 464 := u5x3 (d9751 v h) b377 b22 b466 b465
  exact u2x2 h.g27.c2371 (neg2 b464) (neg2 b64)

theorem d9944 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 381 ∨ v 23 ∨ v 470 ∨ v 469 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b469 : ¬ v 469 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b468 : v 468 := u5x3 (d9752 v h) (neg2 b381) b23 b470 b469
  exact u2x2 h.g27.c2381 (neg2 b468) b61

theorem d9945 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 381 ∨ v 23 ∨ v 470 ∨ v 469 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b469 : ¬ v 469 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b468 : v 468 := u5x3 (d9752 v h) (neg2 b381) b23 b470 b469
  exact u2x2 h.g27.c2382 (neg2 b468) (neg2 b65)

theorem d9947 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 377 ∨ v 23 ∨ v 470 ∨ v 469 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b469 : ¬ v 469 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b468 : v 468 := u5x3 (d9753 v h) b377 b23 b470 b469
  exact u2x2 h.g27.c2382 (neg2 b468) (neg2 b65)

theorem d9948 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 382 ∨ v 24 ∨ v 473 ∨ v 474 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b473 : ¬ v 473 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b472 : v 472 := u5x3 (d9754 v h) (neg2 b382) b24 b473 b474
  exact u2x2 h.g27.c2392 (neg2 b472) b61

theorem d9949 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 382 ∨ v 24 ∨ v 473 ∨ v 474 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b473 : ¬ v 473 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b472 : v 472 := u5x3 (d9754 v h) (neg2 b382) b24 b473 b474
  exact u2x2 h.g27.c2393 (neg2 b472) (neg2 b66)

theorem d9951 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 377 ∨ v 24 ∨ v 473 ∨ v 474 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b473 : ¬ v 473 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b472 : v 472 := u5x3 (d9755 v h) b377 b24 b473 b474
  exact u2x2 h.g27.c2393 (neg2 b472) (neg2 b66)

theorem d9952 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 376 ∨ v 485 ∨ v 26 ∨ v 486 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b484 : v 484 := u5x3 (d9758 v h) (neg2 b376) b485 b26 b486
  exact u2x2 h.g28.c2463 (neg2 b484) b62

theorem d9953 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 376 ∨ v 485 ∨ v 26 ∨ v 486 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b484 : v 484 := u5x3 (d9758 v h) (neg2 b376) b485 b26 b486
  exact u2x2 h.g28.c2464 (neg2 b484) (neg2 b60)

theorem d9955 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 378 ∨ v 485 ∨ v 26 ∨ v 486 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b484 : v 484 := u5x3 (d9759 v h) b378 b485 b26 b486
  exact u2x2 h.g28.c2464 (neg2 b484) (neg2 b60)

theorem d9956 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 377 ∨ v 490 ∨ v 27 ∨ v 489 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b488 : v 488 := u5x3 (d9760 v h) (neg2 b377) b490 b27 b489
  exact u2x2 h.g28.c2474 (neg2 b488) b62

theorem d9957 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 377 ∨ v 490 ∨ v 27 ∨ v 489 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b488 : v 488 := u5x3 (d9760 v h) (neg2 b377) b490 b27 b489
  exact u2x2 h.g28.c2475 (neg2 b488) (neg2 b61)

theorem d9959 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 378 ∨ v 490 ∨ v 27 ∨ v 489 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b488 : v 488 := u5x3 (d9761 v h) b378 b490 b27 b489
  exact u2x2 h.g28.c2475 (neg2 b488) (neg2 b61)

theorem d9960 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 379 ∨ v 493 ∨ v 494 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b492 : v 492 := u5x3 (d9762 v h) (neg2 b379) b493 b494 b29
  exact u2x2 h.g28.c2485 (neg2 b492) b62

theorem d9961 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 379 ∨ v 493 ∨ v 494 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b492 : v 492 := u5x3 (d9762 v h) (neg2 b379) b493 b494 b29
  exact u2x2 h.g28.c2486 (neg2 b492) (neg2 b63)

theorem d9963 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 378 ∨ v 493 ∨ v 494 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b492 : v 492 := u5x3 (d9763 v h) b378 b493 b494 b29
  exact u2x2 h.g28.c2486 (neg2 b492) (neg2 b63)

theorem d9964 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 380 ∨ v 30 ∨ v 497 ∨ v 498 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b496 : v 496 := u5x3 (d9764 v h) (neg2 b380) b30 b497 b498
  exact u2x2 h.g28.c2496 (neg2 b496) b62

theorem d9965 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 380 ∨ v 30 ∨ v 497 ∨ v 498 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b496 : v 496 := u5x3 (d9764 v h) (neg2 b380) b30 b497 b498
  exact u2x2 h.g28.c2497 (neg2 b496) (neg2 b64)

theorem d9967 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 378 ∨ v 30 ∨ v 497 ∨ v 498 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b496 : v 496 := u5x3 (d9765 v h) b378 b30 b497 b498
  exact u2x2 h.g28.c2497 (neg2 b496) (neg2 b64)

theorem d9968 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 381 ∨ v 502 ∨ v 31 ∨ v 501 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b502 : ¬ v 502 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b501 : ¬ v 501 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b500 : v 500 := u5x3 (d9766 v h) (neg2 b381) b502 b31 b501
  exact u2x2 h.g28.c2507 (neg2 b500) b62

theorem d9969 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 381 ∨ v 502 ∨ v 31 ∨ v 501 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b502 : ¬ v 502 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b501 : ¬ v 501 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b500 : v 500 := u5x3 (d9766 v h) (neg2 b381) b502 b31 b501
  exact u2x2 h.g28.c2508 (neg2 b500) (neg2 b65)

theorem d9972 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 382 ∨ v 32 ∨ v 505 ∨ v 506 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b505 : ¬ v 505 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b504 : v 504 := u5x3 (d9768 v h) (neg2 b382) b32 b505 b506
  exact u2x2 h.g29.c2518 (neg2 b504) b62

theorem d9973 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 382 ∨ v 32 ∨ v 505 ∨ v 506 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b505 : ¬ v 505 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b504 : v 504 := u5x3 (d9768 v h) (neg2 b382) b32 b505 b506
  exact u2x2 h.g29.c2519 (neg2 b504) (neg2 b66)

theorem d9975 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 378 ∨ v 32 ∨ v 505 ∨ v 506 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b505 : ¬ v 505 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b504 : v 504 := u5x3 (d9769 v h) b378 b32 b505 b506
  exact u2x2 h.g29.c2519 (neg2 b504) (neg2 b66)

theorem d9976 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 376 ∨ v 34 ∨ v 517 ∨ v 518 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b516 : v 516 := u5x3 (d9772 v h) (neg2 b376) b34 b517 b518
  exact u2x2 h.g29.c2589 (neg2 b516) b63

theorem d9977 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 376 ∨ v 34 ∨ v 517 ∨ v 518 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b516 : v 516 := u5x3 (d9772 v h) (neg2 b376) b34 b517 b518
  exact u2x2 h.g29.c2590 (neg2 b516) (neg2 b60)

theorem d9979 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 379 ∨ v 34 ∨ v 517 ∨ v 518 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b516 : v 516 := u5x3 (d9773 v h) b379 b34 b517 b518
  exact u2x2 h.g29.c2590 (neg2 b516) (neg2 b60)

theorem d9980 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 377 ∨ v 35 ∨ v 522 ∨ v 521 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b520 : v 520 := u5x3 (d9774 v h) (neg2 b377) b35 b522 b521
  exact u2x2 h.g30.c2600 (neg2 b520) b63

theorem d9981 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 377 ∨ v 35 ∨ v 522 ∨ v 521 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b520 : v 520 := u5x3 (d9774 v h) (neg2 b377) b35 b522 b521
  exact u2x2 h.g30.c2601 (neg2 b520) (neg2 b61)

theorem d9983 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 379 ∨ v 35 ∨ v 522 ∨ v 521 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b520 : v 520 := u5x3 (d9775 v h) b379 b35 b522 b521
  exact u2x2 h.g30.c2601 (neg2 b520) (neg2 b61)

theorem d9984 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 378 ∨ v 36 ∨ v 526 ∨ v 525 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b524 : v 524 := u5x3 (d9776 v h) (neg2 b378) b36 b526 b525
  exact u2x2 h.g30.c2611 (neg2 b524) b63

theorem d9985 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 378 ∨ v 36 ∨ v 526 ∨ v 525 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b524 : v 524 := u5x3 (d9776 v h) (neg2 b378) b36 b526 b525
  exact u2x2 h.g30.c2612 (neg2 b524) (neg2 b62)

theorem d9987 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 379 ∨ v 36 ∨ v 526 ∨ v 525 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b524 : v 524 := u5x3 (d9777 v h) b379 b36 b526 b525
  exact u2x2 h.g30.c2612 (neg2 b524) (neg2 b62)

theorem d9988 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 380 ∨ v 38 ∨ v 529 ∨ v 530 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b528 : v 528 := u5x3 (d9778 v h) (neg2 b380) b38 b529 b530
  exact u2x2 h.g30.c2622 (neg2 b528) b63

theorem d9989 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 380 ∨ v 38 ∨ v 529 ∨ v 530 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b528 : v 528 := u5x3 (d9778 v h) (neg2 b380) b38 b529 b530
  exact u2x2 h.g30.c2623 (neg2 b528) (neg2 b64)

theorem d9991 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 379 ∨ v 38 ∨ v 529 ∨ v 530 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b528 : v 528 := u5x3 (d9779 v h) b379 b38 b529 b530
  exact u2x2 h.g30.c2623 (neg2 b528) (neg2 b64)

theorem d9992 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 381 ∨ v 39 ∨ v 534 ∨ v 533 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b532 : v 532 := u5x3 (d9780 v h) (neg2 b381) b39 b534 b533
  exact u2x2 h.g30.c2633 (neg2 b532) b63

theorem d9993 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 381 ∨ v 39 ∨ v 534 ∨ v 533 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b532 : v 532 := u5x3 (d9780 v h) (neg2 b381) b39 b534 b533
  exact u2x2 h.g30.c2634 (neg2 b532) (neg2 b65)

theorem d9995 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 379 ∨ v 39 ∨ v 534 ∨ v 533 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b532 : v 532 := u5x3 (d9781 v h) b379 b39 b534 b533
  exact u2x2 h.g30.c2634 (neg2 b532) (neg2 b65)

theorem d9996 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 382 ∨ v 40 ∨ v 538 ∨ v 537 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b537 : ¬ v 537 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b536 : v 536 := u5x3 (d9782 v h) (neg2 b382) b40 b538 b537
  exact u2x2 h.g30.c2644 (neg2 b536) b63

theorem d9999 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 379 ∨ v 40 ∨ v 538 ∨ v 537 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b537 : ¬ v 537 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b536 : v 536 := u5x3 (d9783 v h) b379 b40 b538 b537
  exact u2x2 h.g30.c2645 (neg2 b536) (neg2 b66)

theorem d10000 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u2x2 h.g13.c1188 (neg2 b244) b102

theorem d10001 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 29 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u3x3 h.g13.c1192 (neg2 b244) (neg2 b101) b29

theorem d10002 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 53 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u3x3 h.g13.c1194 (neg2 b244) (neg2 b104) b53

theorem d10003 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 45 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u3x3 h.g13.c1193 (neg2 b244) (neg2 b103) b45

theorem d10004 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 9 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u3x3 h.g13.c1189 (neg2 b244) (neg2 b98) b9

theorem d10005 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 10 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u3x3 h.g13.c1190 (neg2 b244) (neg2 b99) b10

theorem d10006 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 21 ∨ v 243 ∨ v 242 ∨ v 241 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b244 : v 244 := u5x4 h.g13.c1150 b240 b241 b242 b243
  exact u3x3 h.g13.c1191 (neg2 b244) (neg2 b100) b21

theorem d10007 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 280 ∨ v 277 ∨ v 276 ∨ v 279 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  exact u2x2 h.g15.c1312 (neg2 b278) b89

theorem d10008 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 1 ∨ v 280 ∨ v 277 ∨ v 276 ∨ v 279 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  exact u3x3 h.g15.c1313 (neg2 b278) (neg2 b84) b1

theorem d10009 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 86 ∨ v 280 ∨ v 277 ∨ v 276 ∨ v 279 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  exact u3x3 h.g15.c1315 (neg2 b278) (neg2 b86) b17

theorem d10010 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 25 ∨ v 280 ∨ v 277 ∨ v 276 ∨ v 279 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  exact u3x3 h.g15.c1316 (neg2 b278) (neg2 b87) b25

theorem d10011 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 85 ∨ v 280 ∨ v 277 ∨ v 276 ∨ v 279 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  exact u3x3 h.g15.c1314 (neg2 b278) (neg2 b85) b3

theorem d10012 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 88 ∨ v 280 ∨ v 277 ∨ v 276 ∨ v 279 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b278 : v 278 := u6x3 h.g14.c1288 (neg2 b275) b276 b277 b279 b280
  exact u3x3 h.g15.c1317 (neg2 b278) (neg2 b88) b33

theorem d10014 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 281 ∨ v 286 ∨ v 283 ∨ v 282 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  exact u2x2 h.g15.c1357 (neg2 b284) b89

theorem d10015 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 85 ∨ ¬ v 281 ∨ v 286 ∨ v 283 ∨ v 282 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  exact u3x3 h.g15.c1359 (neg2 b284) (neg2 b85) b4

theorem d10016 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 26 ∨ ¬ v 281 ∨ v 286 ∨ v 283 ∨ v 282 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  exact u3x3 h.g15.c1361 (neg2 b284) (neg2 b87) b26

theorem d10017 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 2 ∨ ¬ v 281 ∨ v 286 ∨ v 283 ∨ v 282 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  exact u3x3 h.g15.c1358 (neg2 b284) (neg2 b84) b2

theorem d10018 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 18 ∨ ¬ v 281 ∨ v 286 ∨ v 283 ∨ v 282 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  exact u3x3 h.g15.c1360 (neg2 b284) (neg2 b86) b18

theorem d10020 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 34 ∨ ¬ v 281 ∨ v 286 ∨ v 283 ∨ v 282 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b284 : v 284 := u6x3 h.g15.c1333 (neg2 b281) b282 b283 b285 b286
  exact u3x3 h.g15.c1362 (neg2 b284) (neg2 b88) b34

theorem d10021 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 292 ∨ v 291 ∨ v 289 ∨ v 288 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  exact u2x2 h.g16.c1402 (neg2 b290) b89

theorem d10022 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 27 ∨ v 292 ∨ v 291 ∨ v 289 ∨ v 288 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  exact u3x3 h.g16.c1406 (neg2 b290) (neg2 b87) b27

theorem d10023 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 84 ∨ v 292 ∨ v 291 ∨ v 289 ∨ v 288 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  exact u3x3 h.g16.c1403 (neg2 b290) (neg2 b84) b5

theorem d10024 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 86 ∨ v 292 ∨ v 291 ∨ v 289 ∨ v 288 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  exact u3x3 h.g16.c1405 (neg2 b290) (neg2 b86) b19

theorem d10025 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 85 ∨ v 292 ∨ v 291 ∨ v 289 ∨ v 288 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  exact u3x3 h.g16.c1404 (neg2 b290) (neg2 b85) b6

theorem d10027 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 90 ∨ v 292 ∨ v 291 ∨ v 289 ∨ v 288 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b290 : v 290 := u6x3 h.g15.c1378 (neg2 b287) b288 b289 b291 b292
  exact u3x3 h.g16.c1408 (neg2 b290) (neg2 b90) b51

theorem d10028 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 298 ∨ v 295 ∨ ¬ v 293 ∨ v 297 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  exact u2x2 h.g16.c1447 (neg2 b296) b89

theorem d10029 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 87 ∨ v 298 ∨ v 295 ∨ ¬ v 293 ∨ v 297 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  exact u3x3 h.g16.c1451 (neg2 b296) (neg2 b87) b28

theorem d10030 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 84 ∨ v 298 ∨ v 295 ∨ ¬ v 293 ∨ v 297 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  exact u3x3 h.g16.c1448 (neg2 b296) (neg2 b84) b7

theorem d10031 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 86 ∨ v 298 ∨ v 295 ∨ ¬ v 293 ∨ v 297 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  exact u3x3 h.g16.c1450 (neg2 b296) (neg2 b86) b20

theorem d10032 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 85 ∨ v 298 ∨ v 295 ∨ ¬ v 293 ∨ v 297 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  exact u3x3 h.g16.c1449 (neg2 b296) (neg2 b85) b8

theorem d10033 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 90 ∨ v 298 ∨ v 295 ∨ ¬ v 293 ∨ v 297 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  exact u3x3 h.g16.c1453 (neg2 b296) (neg2 b90) b52

theorem d10034 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 88 ∨ v 298 ∨ v 295 ∨ ¬ v 293 ∨ v 297 ∨ v 294 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b297 : ¬ v 297 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b296 : v 296 := u6x3 h.g16.c1423 (neg2 b293) b294 b295 b297 b298
  exact u3x3 h.g16.c1452 (neg2 b296) (neg2 b88) b36

theorem d10035 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 299 ∨ v 301 ∨ v 300 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b302 : v 302 := u6x3 h.g17.c1468 (neg2 b299) b300 b301 b303 b304
  exact u2x2 h.g17.c1492 (neg2 b302) b89

theorem d10036 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 84 ∨ ¬ v 299 ∨ v 301 ∨ v 300 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b302 : v 302 := u6x3 h.g17.c1468 (neg2 b299) b300 b301 b303 b304
  exact u3x3 h.g17.c1493 (neg2 b302) (neg2 b84) b9

theorem d10037 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 85 ∨ ¬ v 299 ∨ v 301 ∨ v 300 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b302 : v 302 := u6x3 h.g17.c1468 (neg2 b299) b300 b301 b303 b304
  exact u3x3 h.g17.c1494 (neg2 b302) (neg2 b85) b10

theorem d10038 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 29 ∨ ¬ v 299 ∨ v 301 ∨ v 300 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b302 : v 302 := u6x3 h.g17.c1468 (neg2 b299) b300 b301 b303 b304
  exact u3x3 h.g17.c1496 (neg2 b302) (neg2 b87) b29

theorem d10039 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 90 ∨ ¬ v 299 ∨ v 301 ∨ v 300 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b302 : v 302 := u6x3 h.g17.c1468 (neg2 b299) b300 b301 b303 b304
  exact u3x3 h.g17.c1498 (neg2 b302) (neg2 b90) b53

theorem d10040 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 86 ∨ ¬ v 299 ∨ v 301 ∨ v 300 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b302 : v 302 := u6x3 h.g17.c1468 (neg2 b299) b300 b301 b303 b304
  exact u3x3 h.g17.c1495 (neg2 b302) (neg2 b86) b21

theorem d10041 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 88 ∨ ¬ v 299 ∨ v 301 ∨ v 300 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b302 : v 302 := u6x3 h.g17.c1468 (neg2 b299) b300 b301 b303 b304
  exact u3x3 h.g17.c1497 (neg2 b302) (neg2 b88) b37

theorem d10042 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 310 ∨ ¬ v 305 ∨ v 307 ∨ v 306 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  exact u2x2 h.g17.c1545 (neg2 b309) b96

theorem d10043 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 94 ∨ v 310 ∨ ¬ v 305 ∨ v 307 ∨ v 306 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  exact u3x3 h.g17.c1549 (neg2 b309) (neg2 b94) b30

theorem d10044 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 93 ∨ v 310 ∨ ¬ v 305 ∨ v 307 ∨ v 306 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  exact u3x3 h.g17.c1548 (neg2 b309) (neg2 b93) b22

theorem d10045 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 91 ∨ v 310 ∨ ¬ v 305 ∨ v 307 ∨ v 306 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  exact u3x3 h.g17.c1546 (neg2 b309) (neg2 b91) b11

theorem d10047 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 92 ∨ v 310 ∨ ¬ v 305 ∨ v 307 ∨ v 306 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  exact u3x3 h.g17.c1547 (neg2 b309) (neg2 b92) b12

theorem d10048 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 95 ∨ v 310 ∨ ¬ v 305 ∨ v 307 ∨ v 306 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b309 : v 309 := u5x2 (d4236 v h) (neg2 b305) b310 b306 b307
  exact u3x3 h.g17.c1550 (neg2 b309) (neg2 b95) b38

theorem d10049 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 316 ∨ v 312 ∨ v 313 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  exact u2x2 h.g18.c1583 (neg2 b314) b89

theorem d10050 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 84 ∨ v 316 ∨ v 312 ∨ v 313 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  exact u3x3 h.g18.c1584 (neg2 b314) (neg2 b84) b13

theorem d10051 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 85 ∨ v 316 ∨ v 312 ∨ v 313 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  exact u3x3 h.g18.c1585 (neg2 b314) (neg2 b85) b14

theorem d10052 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 31 ∨ v 316 ∨ v 312 ∨ v 313 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  exact u3x3 h.g18.c1587 (neg2 b314) (neg2 b87) b31

theorem d10053 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 86 ∨ v 316 ∨ v 312 ∨ v 313 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  exact u3x3 h.g18.c1586 (neg2 b314) (neg2 b86) b23

theorem d10054 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 90 ∨ v 316 ∨ v 312 ∨ v 313 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  exact u3x3 h.g18.c1589 (neg2 b314) (neg2 b90) b55

theorem d10055 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 88 ∨ v 316 ∨ v 312 ∨ v 313 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b314 : v 314 := u5x0 (d4237 v h) (neg2 b311) b312 b316 b313
  exact u3x3 h.g18.c1588 (neg2 b314) (neg2 b88) b39

theorem d10056 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b320 : v 320 := u5x0 (d4238 v h) b321 b319 b318 (neg2 b317)
  exact u2x2 h.g18.c1629 (neg2 b320) b89

theorem d10057 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 85 ∨ ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b320 : v 320 := u5x0 (d4238 v h) b321 b319 b318 (neg2 b317)
  exact u3x3 h.g18.c1631 (neg2 b320) (neg2 b85) b16

theorem d10058 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 87 ∨ ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b320 : v 320 := u5x0 (d4238 v h) b321 b319 b318 (neg2 b317)
  exact u3x3 h.g18.c1633 (neg2 b320) (neg2 b87) b32

theorem d10059 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 84 ∨ ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b320 : v 320 := u5x0 (d4238 v h) b321 b319 b318 (neg2 b317)
  exact u3x3 h.g18.c1630 (neg2 b320) (neg2 b84) b15

theorem d10060 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 86 ∨ ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b320 : v 320 := u5x0 (d4238 v h) b321 b319 b318 (neg2 b317)
  exact u3x3 h.g18.c1632 (neg2 b320) (neg2 b86) b24

theorem d10061 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 90 ∨ ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b320 : v 320 := u5x0 (d4238 v h) b321 b319 b318 (neg2 b317)
  exact u3x3 h.g18.c1635 (neg2 b320) (neg2 b90) b56

theorem d10062 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 88 ∨ ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b320 : v 320 := u5x0 (d4238 v h) b321 b319 b318 (neg2 b317)
  exact u3x3 h.g18.c1634 (neg2 b320) (neg2 b88) b40

theorem d10063 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 328 ∨ v 325 ∨ v 324 ∨ v 327 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u2x2 h.g19.c1684 (neg2 b326) b90

theorem d10064 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 1 ∨ v 328 ∨ v 325 ∨ v 324 ∨ v 327 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u3x3 h.g19.c1685 (neg2 b326) (neg2 b84) b1

theorem d10065 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 86 ∨ v 328 ∨ v 325 ∨ v 324 ∨ v 327 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u3x3 h.g19.c1687 (neg2 b326) (neg2 b86) b17

theorem d10066 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 88 ∨ v 328 ∨ v 325 ∨ v 324 ∨ v 327 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u3x3 h.g19.c1689 (neg2 b326) (neg2 b88) b33

theorem d10067 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 25 ∨ v 328 ∨ v 325 ∨ v 324 ∨ v 327 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u3x3 h.g19.c1688 (neg2 b326) (neg2 b87) b25

theorem d10068 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 85 ∨ v 328 ∨ v 325 ∨ v 324 ∨ v 327 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u3x3 h.g19.c1686 (neg2 b326) (neg2 b85) b3

theorem d10069 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 89 ∨ v 328 ∨ v 325 ∨ v 324 ∨ v 327 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b326 : v 326 := u6x3 h.g18.c1660 (neg2 b323) b324 b325 b327 b328
  exact u3x3 h.g19.c1690 (neg2 b326) (neg2 b89) b41

theorem d10070 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 334 ∨ v 331 ∨ ¬ v 329 ∨ v 333 ∨ v 330 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b332 : v 332 := u6x3 h.g19.c1705 (neg2 b329) b330 b331 b333 b334
  exact u2x2 h.g19.c1729 (neg2 b332) b90

theorem d10071 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 85 ∨ v 334 ∨ v 331 ∨ ¬ v 329 ∨ v 333 ∨ v 330 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b332 : v 332 := u6x3 h.g19.c1705 (neg2 b329) b330 b331 b333 b334
  exact u3x3 h.g19.c1731 (neg2 b332) (neg2 b85) b4

theorem d10072 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 26 ∨ v 334 ∨ v 331 ∨ ¬ v 329 ∨ v 333 ∨ v 330 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b332 : v 332 := u6x3 h.g19.c1705 (neg2 b329) b330 b331 b333 b334
  exact u3x3 h.g19.c1733 (neg2 b332) (neg2 b87) b26

theorem d10073 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 2 ∨ v 334 ∨ v 331 ∨ ¬ v 329 ∨ v 333 ∨ v 330 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b332 : v 332 := u6x3 h.g19.c1705 (neg2 b329) b330 b331 b333 b334
  exact u3x3 h.g19.c1730 (neg2 b332) (neg2 b84) b2

theorem d10074 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 18 ∨ v 334 ∨ v 331 ∨ ¬ v 329 ∨ v 333 ∨ v 330 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b332 : v 332 := u6x3 h.g19.c1705 (neg2 b329) b330 b331 b333 b334
  exact u3x3 h.g19.c1732 (neg2 b332) (neg2 b86) b18

theorem d10076 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 34 ∨ v 334 ∨ v 331 ∨ ¬ v 329 ∨ v 333 ∨ v 330 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b332 : v 332 := u6x3 h.g19.c1705 (neg2 b329) b330 b331 b333 b334
  exact u3x3 h.g19.c1734 (neg2 b332) (neg2 b88) b34

theorem d10077 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 340 ∨ v 337 ∨ ¬ v 335 ∨ v 339 ∨ v 336 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b338 : v 338 := u6x3 h.g19.c1750 (neg2 b335) b336 b337 b339 b340
  exact u2x2 h.g20.c1774 (neg2 b338) b90

theorem d10079 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 84 ∨ v 340 ∨ v 337 ∨ ¬ v 335 ∨ v 339 ∨ v 336 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b338 : v 338 := u6x3 h.g19.c1750 (neg2 b335) b336 b337 b339 b340
  exact u3x3 h.g20.c1775 (neg2 b338) (neg2 b84) b5

theorem d10080 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 86 ∨ v 340 ∨ v 337 ∨ ¬ v 335 ∨ v 339 ∨ v 336 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b338 : v 338 := u6x3 h.g19.c1750 (neg2 b335) b336 b337 b339 b340
  exact u3x3 h.g20.c1777 (neg2 b338) (neg2 b86) b19

theorem d10081 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 85 ∨ v 340 ∨ v 337 ∨ ¬ v 335 ∨ v 339 ∨ v 336 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b338 : v 338 := u6x3 h.g19.c1750 (neg2 b335) b336 b337 b339 b340
  exact u3x3 h.g20.c1776 (neg2 b338) (neg2 b85) b6

theorem d10082 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 89 ∨ v 340 ∨ v 337 ∨ ¬ v 335 ∨ v 339 ∨ v 336 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b338 : v 338 := u6x3 h.g19.c1750 (neg2 b335) b336 b337 b339 b340
  exact u3x3 h.g20.c1780 (neg2 b338) (neg2 b89) b43

theorem d10083 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 88 ∨ v 340 ∨ v 337 ∨ ¬ v 335 ∨ v 339 ∨ v 336 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b338 : v 338 := u6x3 h.g19.c1750 (neg2 b335) b336 b337 b339 b340
  exact u3x3 h.g20.c1779 (neg2 b338) (neg2 b88) b35

theorem d10084 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 342 ∨ v 343 ∨ ¬ v 341 ∨ v 345 ∨ v 346 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  exact u2x2 h.g20.c1819 (neg2 b344) b90

theorem d10086 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 84 ∨ v 342 ∨ v 343 ∨ ¬ v 341 ∨ v 345 ∨ v 346 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  exact u3x3 h.g20.c1820 (neg2 b344) (neg2 b84) b7

theorem d10087 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 86 ∨ v 342 ∨ v 343 ∨ ¬ v 341 ∨ v 345 ∨ v 346 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  exact u3x3 h.g20.c1822 (neg2 b344) (neg2 b86) b20

theorem d10088 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 85 ∨ v 342 ∨ v 343 ∨ ¬ v 341 ∨ v 345 ∨ v 346 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  exact u3x3 h.g20.c1821 (neg2 b344) (neg2 b85) b8

theorem d10089 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 89 ∨ v 342 ∨ v 343 ∨ ¬ v 341 ∨ v 345 ∨ v 346 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  exact u3x3 h.g20.c1825 (neg2 b344) (neg2 b89) b44

theorem d10090 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 88 ∨ v 342 ∨ v 343 ∨ ¬ v 341 ∨ v 345 ∨ v 346 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b344 : v 344 := u6x3 h.g20.c1795 (neg2 b341) b342 b343 b345 b346
  exact u3x3 h.g20.c1824 (neg2 b344) (neg2 b88) b36

theorem d10091 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 352 ∨ ¬ v 347 ∨ v 349 ∨ v 351 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  exact u2x2 h.g21.c1864 (neg2 b350) b90

theorem d10092 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 84 ∨ v 352 ∨ ¬ v 347 ∨ v 349 ∨ v 351 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  exact u3x3 h.g21.c1865 (neg2 b350) (neg2 b84) b9

theorem d10093 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 45 ∨ v 352 ∨ ¬ v 347 ∨ v 349 ∨ v 351 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  exact u3x3 h.g21.c1870 (neg2 b350) (neg2 b89) b45

theorem d10094 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 88 ∨ v 352 ∨ ¬ v 347 ∨ v 349 ∨ v 351 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  exact u3x3 h.g21.c1869 (neg2 b350) (neg2 b88) b37

theorem d10095 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 85 ∨ v 352 ∨ ¬ v 347 ∨ v 349 ∨ v 351 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  exact u3x3 h.g21.c1866 (neg2 b350) (neg2 b85) b10

theorem d10096 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 29 ∨ v 352 ∨ ¬ v 347 ∨ v 349 ∨ v 351 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  exact u3x3 h.g21.c1868 (neg2 b350) (neg2 b87) b29

theorem d10097 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 86 ∨ v 352 ∨ ¬ v 347 ∨ v 349 ∨ v 351 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b350 : v 350 := u6x3 h.g21.c1840 (neg2 b347) b348 b349 b351 b352
  exact u3x3 h.g21.c1867 (neg2 b350) (neg2 b86) b21

theorem d10098 (v : Nat → Prop) (h : Inputs v) : v 97 ∨ v 354 ∨ v 355 ∨ ¬ v 353 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : ¬ v 97 := fun z => rejected (Or.inl z)
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  exact u2x2 h.g21.c1917 (neg2 b357) b97

theorem d10099 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 94 ∨ v 354 ∨ v 355 ∨ ¬ v 353 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  exact u3x3 h.g21.c1921 (neg2 b357) (neg2 b94) b30

theorem d10100 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 93 ∨ v 354 ∨ v 355 ∨ ¬ v 353 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  exact u3x3 h.g21.c1920 (neg2 b357) (neg2 b93) b22

theorem d10102 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 95 ∨ v 354 ∨ v 355 ∨ ¬ v 353 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  exact u3x3 h.g21.c1922 (neg2 b357) (neg2 b95) b38

theorem d10103 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 91 ∨ v 354 ∨ v 355 ∨ ¬ v 353 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  exact u3x3 h.g21.c1918 (neg2 b357) (neg2 b91) b11

theorem d10104 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 92 ∨ v 354 ∨ v 355 ∨ ¬ v 353 ∨ v 358 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b357 : v 357 := u5x2 (d4239 v h) b358 (neg2 b353) b354 b355
  exact u3x3 h.g21.c1919 (neg2 b357) (neg2 b92) b12

theorem d10105 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 364 ∨ ¬ v 359 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  exact u2x2 h.g22.c1955 (neg2 b362) b90

theorem d10106 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 84 ∨ v 364 ∨ ¬ v 359 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  exact u3x3 h.g22.c1956 (neg2 b362) (neg2 b84) b13

theorem d10107 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 85 ∨ v 364 ∨ ¬ v 359 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  exact u3x3 h.g22.c1957 (neg2 b362) (neg2 b85) b14

theorem d10108 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 31 ∨ v 364 ∨ ¬ v 359 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  exact u3x3 h.g22.c1959 (neg2 b362) (neg2 b87) b31

theorem d10109 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ v 364 ∨ ¬ v 359 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  exact u3x3 h.g22.c1961 (neg2 b362) (neg2 b89) b47

theorem d10110 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 86 ∨ v 364 ∨ ¬ v 359 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  exact u3x3 h.g22.c1958 (neg2 b362) (neg2 b86) b23

theorem d10111 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 88 ∨ v 364 ∨ ¬ v 359 ∨ v 361 ∨ v 360 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b362 : v 362 := u5x0 (d4240 v h) (neg2 b359) b364 b361 b360
  exact u3x3 h.g22.c1960 (neg2 b362) (neg2 b88) b39

theorem d10112 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 365 ∨ v 367 ∨ v 366 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b368 : v 368 := u5x0 (d4241 v h) (neg2 b365) b369 b366 b367
  exact u2x2 h.g22.c2001 (neg2 b368) b90

theorem d10113 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 85 ∨ ¬ v 365 ∨ v 367 ∨ v 366 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x0 (d4241 v h) (neg2 b365) b369 b366 b367
  exact u3x3 h.g22.c2003 (neg2 b368) (neg2 b85) b16

theorem d10114 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 87 ∨ ¬ v 365 ∨ v 367 ∨ v 366 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x0 (d4241 v h) (neg2 b365) b369 b366 b367
  exact u3x3 h.g22.c2005 (neg2 b368) (neg2 b87) b32

theorem d10115 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 84 ∨ ¬ v 365 ∨ v 367 ∨ v 366 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x0 (d4241 v h) (neg2 b365) b369 b366 b367
  exact u3x3 h.g22.c2002 (neg2 b368) (neg2 b84) b15

theorem d10116 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 86 ∨ ¬ v 365 ∨ v 367 ∨ v 366 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x0 (d4241 v h) (neg2 b365) b369 b366 b367
  exact u3x3 h.g22.c2004 (neg2 b368) (neg2 b86) b24

theorem d10118 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 88 ∨ ¬ v 365 ∨ v 367 ∨ v 366 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b368 : v 368 := u5x0 (d4241 v h) (neg2 b365) b369 b366 b367
  exact u3x3 h.g22.c2006 (neg2 b368) (neg2 b88) b40

theorem d10119 (v : Nat → Prop) (h : Inputs v) : v 347 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : ¬ v 347 := fun z => rejected (Or.inl z)
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u2x2 h.g29.c2568 (neg2 b510) b347

theorem d10120 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 353 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2573 (neg2 b510) (neg2 b353) b38

theorem d10121 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 335 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2571 (neg2 b510) (neg2 b335) b35

theorem d10122 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 33 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2569 (neg2 b510) (neg2 b323) b33

theorem d10123 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 365 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2575 (neg2 b510) (neg2 b365) b40

theorem d10124 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 341 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2572 (neg2 b510) (neg2 b341) b36

theorem d10125 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 359 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2574 (neg2 b510) (neg2 b359) b39

theorem d10126 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 329 ∨ v 509 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  exact u3x3 h.g29.c2570 (neg2 b510) (neg2 b329) b34

theorem d10127 (v : Nat → Prop) (h : Inputs v) : v 305 ∨ v 542 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : ¬ v 305 := fun z => rejected (Or.inl z)
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u2x2 h.g31.c2686 (neg2 b541) b305

theorem d10128 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 293 ∨ v 542 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u3x3 h.g31.c2690 (neg2 b541) (neg2 b293) b7

theorem d10129 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 287 ∨ v 542 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u3x3 h.g31.c2689 (neg2 b541) (neg2 b287) b5

theorem d10130 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 2 ∨ v 542 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u3x3 h.g31.c2688 (neg2 b541) (neg2 b281) b2

theorem d10131 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 311 ∨ v 542 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u3x3 h.g31.c2692 (neg2 b541) (neg2 b311) b13

theorem d10133 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 299 ∨ v 542 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u3x3 h.g31.c2691 (neg2 b541) (neg2 b299) b9

theorem d10134 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 317 ∨ v 542 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b541 : v 541 := u5x3 h.g30.c2661 (neg2 b84) b539 b540 b542
  exact u3x3 h.g31.c2693 (neg2 b541) (neg2 b317) b15

theorem d10135 (v : Nat → Prop) (h : Inputs v) : v 305 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : ¬ v 305 := fun z => rejected (Or.inl z)
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u2x2 h.g31.c2727 (neg2 b545) b305

theorem d10136 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 293 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u3x3 h.g31.c2731 (neg2 b545) (neg2 b293) b8

theorem d10137 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 311 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u3x3 h.g31.c2733 (neg2 b545) (neg2 b311) b14

theorem d10138 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 16 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u3x3 h.g31.c2734 (neg2 b545) (neg2 b317) b16

theorem d10139 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 299 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u3x3 h.g31.c2732 (neg2 b545) (neg2 b299) b10

theorem d10140 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 4 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u3x3 h.g31.c2729 (neg2 b545) (neg2 b281) b4

theorem d10141 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 287 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u3x3 h.g31.c2730 (neg2 b545) (neg2 b287) b6

theorem d10142 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 275 ∨ v 546 ∨ v 544 ∨ v 543 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b545 : v 545 := u5x3 h.g31.c2702 (neg2 b85) b543 b544 b546
  exact u3x3 h.g31.c2728 (neg2 b545) (neg2 b275) b3

theorem d10143 (v : Nat → Prop) (h : Inputs v) : v 305 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : ¬ v 305 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u2x2 h.g32.c2768 (neg2 b549) b305

theorem d10144 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 311 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u3x3 h.g32.c2774 (neg2 b549) (neg2 b311) b23

theorem d10145 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u3x3 h.g32.c2769 (neg2 b549) (neg2 b275) b17

theorem d10146 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 20 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u3x3 h.g32.c2772 (neg2 b549) (neg2 b293) b20

theorem d10147 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 18 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u3x3 h.g32.c2770 (neg2 b549) (neg2 b281) b18

theorem d10148 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 287 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u3x3 h.g32.c2771 (neg2 b549) (neg2 b287) b19

theorem d10149 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 317 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u3x3 h.g32.c2775 (neg2 b549) (neg2 b317) b24

theorem d10150 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 299 ∨ ¬ v 86 ∨ v 548 ∨ v 547 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b549 : v 549 := u5x3 h.g31.c2743 (neg2 b86) b547 b548 b550
  exact u3x3 h.g32.c2773 (neg2 b549) (neg2 b299) b21

theorem d10151 (v : Nat → Prop) (h : Inputs v) : v 305 ∨ v 554 ∨ v 552 ∨ v 551 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : ¬ v 305 := fun z => rejected (Or.inl z)
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  exact u2x2 h.g32.c2809 (neg2 b553) b305

theorem d10152 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 293 ∨ v 554 ∨ v 552 ∨ v 551 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  exact u3x3 h.g32.c2813 (neg2 b553) (neg2 b293) b28

theorem d10153 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ v 554 ∨ v 552 ∨ v 551 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  exact u3x3 h.g32.c2810 (neg2 b553) (neg2 b275) b25

theorem d10154 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 317 ∨ v 554 ∨ v 552 ∨ v 551 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  exact u3x3 h.g32.c2816 (neg2 b553) (neg2 b317) b32

theorem d10155 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 311 ∨ v 554 ∨ v 552 ∨ v 551 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  exact u3x3 h.g32.c2815 (neg2 b553) (neg2 b311) b31

theorem d10157 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 26 ∨ v 554 ∨ v 552 ∨ v 551 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  exact u3x3 h.g32.c2811 (neg2 b553) (neg2 b281) b26

theorem d10158 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 29 ∨ v 554 ∨ v 552 ∨ v 551 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b553 : v 553 := u5x3 h.g32.c2784 (neg2 b87) b551 b552 b554
  exact u3x3 h.g32.c2814 (neg2 b553) (neg2 b299) b29

theorem d10159 (v : Nat → Prop) (h : Inputs v) : v 305 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : ¬ v 305 := fun z => rejected (Or.inl z)
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u2x2 h.g33.c2850 (neg2 b557) b305

theorem d10160 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 287 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u3x3 h.g33.c2853 (neg2 b557) (neg2 b287) b35

theorem d10161 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 33 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u3x3 h.g33.c2851 (neg2 b557) (neg2 b275) b33

theorem d10162 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 317 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u3x3 h.g33.c2857 (neg2 b557) (neg2 b317) b40

theorem d10163 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 299 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u3x3 h.g33.c2855 (neg2 b557) (neg2 b299) b37

theorem d10164 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 293 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u3x3 h.g33.c2854 (neg2 b557) (neg2 b293) b36

theorem d10165 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 311 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u3x3 h.g33.c2856 (neg2 b557) (neg2 b311) b39

theorem d10166 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 34 ∨ v 558 ∨ v 556 ∨ v 555 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b555 : ¬ v 555 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b557 : v 557 := u5x3 h.g32.c2825 (neg2 b88) b555 b556 b558
  exact u3x3 h.g33.c2852 (neg2 b557) (neg2 b281) b34

theorem d10167 (v : Nat → Prop) (h : Inputs v) : v 353 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : ¬ v 353 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u2x2 h.g33.c2900 (neg2 b562) b353

theorem d10168 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 329 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u3x3 h.g33.c2902 (neg2 b562) (neg2 b329) b42

theorem d10169 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 347 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u3x3 h.g33.c2905 (neg2 b562) (neg2 b347) b45

theorem d10170 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 341 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u3x3 h.g33.c2904 (neg2 b562) (neg2 b341) b44

theorem d10171 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 335 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u3x3 h.g33.c2903 (neg2 b562) (neg2 b335) b43

theorem d10172 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 359 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u3x3 h.g33.c2906 (neg2 b562) (neg2 b359) b47

theorem d10173 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 323 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u3x3 h.g33.c2901 (neg2 b562) (neg2 b323) b41

theorem d10174 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 365 ∨ ¬ v 89 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b562 : v 562 := u4x1 (d4242 v h) (neg2 b89) b559 b560
  exact u3x3 h.g33.c2907 (neg2 b562) (neg2 b365) b48

theorem d10175 (v : Nat → Prop) (h : Inputs v) : v 305 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : ¬ v 305 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u2x2 h.g33.c2933 (neg2 b565) b305

theorem d10176 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 293 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2937 (neg2 b565) (neg2 b293) b52

theorem d10177 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 311 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2939 (neg2 b565) (neg2 b311) b55

theorem d10178 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 50 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2935 (neg2 b565) (neg2 b281) b50

theorem d10179 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 275 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2934 (neg2 b565) (neg2 b275) b49

theorem d10180 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 287 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2936 (neg2 b565) (neg2 b287) b51

theorem d10181 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 53 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2938 (neg2 b565) (neg2 b299) b53

theorem d10182 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 317 ∨ ¬ v 90 ∨ v 564 ∨ v 563 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b563 : ¬ v 563 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b565 : v 565 := u4x0 (d4243 v h) (neg2 b90) b563 b564
  exact u3x3 h.g33.c2940 (neg2 b565) (neg2 b317) b56

theorem d10183 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 570 ∨ v 567 ∨ v 568 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inl z))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  exact u2x2 h.g34.c2983 (neg2 b569) b311

theorem d10184 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 305 ∨ v 570 ∨ v 567 ∨ v 568 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  exact u3x3 h.g34.c2989 (neg2 b569) (neg2 b305) b11

theorem d10185 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 293 ∨ v 570 ∨ v 567 ∨ v 568 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  exact u3x3 h.g34.c2987 (neg2 b569) (neg2 b293) b7

theorem d10186 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 299 ∨ v 570 ∨ v 567 ∨ v 568 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  exact u3x3 h.g34.c2988 (neg2 b569) (neg2 b299) b9

theorem d10189 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 1 ∨ v 570 ∨ v 567 ∨ v 568 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  exact u3x3 h.g34.c2984 (neg2 b569) (neg2 b275) b1

theorem d10190 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 317 ∨ v 570 ∨ v 567 ∨ v 568 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b569 : v 569 := u5x3 h.g33.c2958 (neg2 b91) b567 b568 b570
  exact u3x3 h.g34.c2990 (neg2 b569) (neg2 b317) b15

theorem d10191 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inl z))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u2x2 h.g34.c3024 (neg2 b573) b311

theorem d10192 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 305 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u3x3 h.g34.c3030 (neg2 b573) (neg2 b305) b12

theorem d10193 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 293 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u3x3 h.g34.c3028 (neg2 b573) (neg2 b293) b8

theorem d10194 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 16 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u3x3 h.g34.c3031 (neg2 b573) (neg2 b317) b16

theorem d10195 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 299 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u3x3 h.g34.c3029 (neg2 b573) (neg2 b299) b10

theorem d10196 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 287 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u3x3 h.g34.c3027 (neg2 b573) (neg2 b287) b6

theorem d10197 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 4 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u3x3 h.g34.c3026 (neg2 b573) (neg2 b281) b4

theorem d10198 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 275 ∨ v 574 ∨ v 572 ∨ v 571 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b573 : v 573 := u5x3 h.g34.c2999 (neg2 b92) b571 b572 b574
  exact u3x3 h.g34.c3025 (neg2 b573) (neg2 b275) b3

theorem d10199 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u2x2 h.g35.c3065 (neg2 b577) b311

theorem d10200 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 18 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u3x3 h.g35.c3067 (neg2 b577) (neg2 b281) b18

theorem d10201 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 20 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u3x3 h.g35.c3069 (neg2 b577) (neg2 b293) b20

theorem d10202 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 305 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u3x3 h.g35.c3071 (neg2 b577) (neg2 b305) b22

theorem d10203 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 287 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u3x3 h.g35.c3068 (neg2 b577) (neg2 b287) b19

theorem d10204 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u3x3 h.g35.c3066 (neg2 b577) (neg2 b275) b17

theorem d10205 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 317 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u3x3 h.g35.c3072 (neg2 b577) (neg2 b317) b24

theorem d10206 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 299 ∨ v 576 ∨ v 578 ∨ v 575 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b577 : v 577 := u5x3 h.g34.c3040 (neg2 b93) b575 b576 b578
  exact u3x3 h.g35.c3070 (neg2 b577) (neg2 b299) b21

theorem d10207 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u2x2 h.g35.c3106 (neg2 b581) b311

theorem d10208 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 293 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u3x3 h.g35.c3110 (neg2 b581) (neg2 b293) b28

theorem d10209 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u3x3 h.g35.c3107 (neg2 b581) (neg2 b275) b25

theorem d10210 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 317 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u3x3 h.g35.c3113 (neg2 b581) (neg2 b317) b32

theorem d10211 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 305 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u3x3 h.g35.c3112 (neg2 b581) (neg2 b305) b30

end Cached8101.AsymSevenEight
