import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup16

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10511 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 475 ∨ ¬ v 508 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u7x0 (d10376 v h) b476 b475 (neg2 b508) b208 b207 b206
  exact u5x5 (d10317 v h) (neg2 b508) (neg2 b477) b208 b207 b206

theorem d10514 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 70 ∨ v 172 ∨ v 173 ∨ ¬ v 445 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u7x0 (d10413 v h) b69 b70 b172 b173 (neg2 b445) (neg2 b375)
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d10515 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 70 ∨ v 172 ∨ v 173 ∨ ¬ v 444 ∨ ¬ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u7x0 (d10414 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b374)
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d10516 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 70 ∨ v 172 ∨ v 173 ∨ ¬ v 444 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u7x0 (d10415 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b375)
  exact u3x3 (d10328 v h) (neg2 b68) b172 b173

theorem d10521 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 336 ∨ ¬ v 86 ∨ v 19 ∨ v 340 ∨ v 292 ∨ v 288 ∨ v 291 ∨ v 339 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : v 443 := u10x8 (d9567 v h) (neg2 b79) (neg2 b86) b19 b336 b340 b288 b292 b291 b339
  exact u2x2 h.g26.c2287 (neg2 b443) (neg2 b79)

theorem d10522 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 288 ∨ ¬ v 93 ∨ v 19 ∨ ¬ v 79 ∨ v 336 ∨ v 340 ∨ v 292 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : v 444 := u10x9 (d9571 v h) (neg2 b79) b340 b336 b19 b288 (neg2 b85) (neg2 b93) b292 b6
  exact u2x2 h.g26.c2300 (neg2 b444) (neg2 b79)

theorem d10527 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr z)
  have b136 : v 136 := u3x1 (d10457 v h) (neg2 b70) b138
  exact u2x2 h.g40.c3566 (neg2 b70) (neg2 b136)

theorem d10529 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 59 ∨ v 136 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  exact u6x6 (d4379 v h) b3 (neg2 b85) b136 b71 (neg2 b59) b139

theorem d10534 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 81 ∨ v 37 ∨ v 241 ∨ v 614 ∨ v 242 ∨ v 586 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  exact u8x8 (d4233 v h) b37 b242 b614 b586 b241 b240 (neg2 b299) (neg2 b81)

theorem d10535 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 138 ∨ v 29 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  exact u5x5 (d5581 v h) (neg2 b138) b207 b208 b240 b29

theorem d10536 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 29 ∨ v 27 ∨ ¬ v 172 ∨ v 206 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  exact u8x8 (d5717 v h) (neg2 b172) b242 b206 b205 b208 b240 b27 b29

theorem d10537 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 379 ∨ ¬ v 341 ∨ v 58 ∨ v 70 ∨ v 346 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  exact u8x8 (d5480 v h) b379 b346 b345 b71 b58 (neg2 b341) b70 b7

theorem d10540 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 280 ∨ ¬ v 81 ∨ ¬ v 62 ∨ v 1 ∨ v 70 ∨ v 328 ∨ v 279 ∨ v 33 ∨ v 327 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  exact u11x11 (d5985 v h) (neg2 b81) b327 b279 b70 (neg2 b62) b328 b280 b33 b71 b1 b7

theorem d10541 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ v 33 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 612 ∨ v 24 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  exact u10x10 (d6122 v h) (neg2 b323) b24 b611 b575 b17 b612 b33 (neg2 b102) (neg2 b93) b576

theorem d10548 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 24 ∨ ¬ v 444 ∨ v 547 ∨ ¬ v 86 ∨ ¬ v 93 ∨ v 19 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  exact u9x9 (d8228 v h) b24 b547 b23 b611 b19 (neg2 b93) (neg2 b102) (neg2 b86) (neg2 b444)

theorem d10549 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  exact u5x5 (d8285 v h) b68 b70 b69 (neg2 b63) b139

theorem d10551 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 157 ∨ ¬ v 12 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  exact u5x5 (d7287 v h) (neg2 b157) (neg2 b12) b71 (neg2 b33) (neg2 b59)

theorem d10553 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 12 ∨ ¬ v 59 ∨ ¬ v 152 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b152 : v 152 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  exact u5x5 (d7286 v h) (neg2 b152) (neg2 b25) (neg2 b12) b71 (neg2 b59)

theorem d10555 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ ¬ v 612 ∨ v 33 ∨ ¬ v 34 ∨ v 514 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b62 : ¬ v 62 := u3x1 h.g39.c3440 (neg2 b612) b36
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b275 : ¬ v 275 := u2x1 h.g29.c2581 (neg2 b513)
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d10556 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 9 ∨ v 476 ∨ v 36 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 378 ∨ ¬ v 173 ∨ v 59 ∨ v 33 ∨ v 514 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b513 : v 513 := u4x1 (d9770 v h) b63 b514 b33
  have b299 : v 299 := u2x1 h.g29.c2580 (neg2 b513)
  have b275 : ¬ v 275 := u2x1 h.g29.c2581 (neg2 b513)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b398 : v 398 := u5x4 (d9720 v h) b59 (neg2 b379) b9 b397
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b394 : v 394 := u5x3 (d9718 v h) b59 (neg2 b378) b393 b7
  have b347 : ¬ v 347 := u2x1 h.g24.c2113 (neg2 b398)
  have b53 : v 53 := u2x1 h.g24.c2114 (neg2 b398)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b21 : ¬ v 21 := u4x1 h.g4.c411 (neg2 b20) (neg2 b52) (neg2 b53)
  have b293 : ¬ v 293 := u3x1 h.g29.c2564 (neg2 b509) b36
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d10557 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 444 ∨ v 21 ∨ v 540 ∨ v 9 ∨ v 124 ∨ v 476 ∨ ¬ v 208 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ ¬ v 612 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b539 : ¬ v 539 := u3x0 h.g30.c2673 (neg2 b378) b7
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b375 : v 375 := u5x3 (d10305 v h) b7 (neg2 b378) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b341 : ¬ v 341 := u3x1 h.g23.c2067 (neg2 b375) b7
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b84 : ¬ v 84 := u6x5 (d10133 v h) b9 (neg2 b299) b542 b540 b539
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  have b58 : v 58 := u6x0 (d9796 v h) (neg2 b75) b124 b33 b123 b122
  have b475 : ¬ v 475 := u2x0 h.g27.c2411 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  exact u6x6 (d10351 v h) b445 b443 b444 (neg2 b477) (neg2 b208) (neg2 b173)

theorem d10558 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 21 ∨ v 9 ∨ v 248 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 258 ∨ ¬ v 612 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b73 : v 73 := u2x0 h.g10.c873 (neg2 b66)
  have b57 : v 57 := u2x0 h.g7.c597 (neg2 b66)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b247 : v 247 := u6x5 (d9880 v h) b81 (neg2 b57) b248 b249 b9
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  exact u4x4 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18) (neg2 b22)

theorem d10559 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 9 ∨ ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ ¬ v 612 ∨ v 33 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u2x1 h.g41.c3887 (neg2 b173)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b62 : ¬ v 62 := u3x1 h.g39.c3440 (neg2 b612) b36
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b540 : ¬ v 540 := u3x0 h.g31.c2683 (neg2 b63) b9
  have b21 : ¬ v 21 := u4x1 h.g4.c346 (neg2 b18) (neg2 b34) (neg2 b37)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b299 : ¬ v 299 := u15x0 (d10557 v h) b444 b21 b540 b9 b124 b476 (neg2 b208) b7 (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) b33
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b40 : ¬ v 40 := u9x0 (d10558 v h) b21 b9 b248 (neg2 b2) (neg2 b18) b258 (neg2 b612) (neg2 b34)
  have b508 : ¬ v 508 := u3x0 h.g29.c2559 (neg2 b66) b40
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b17 : v 17 := u5x1 (d10482 v h) (neg2 b275) b576 b578 (neg2 b93)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b84 : ¬ v 84 := u5x4 (d8416 v h) (neg2 b275) b542 b1 b540
  have b58 : ¬ v 58 := u2x1 h.g27.c2411 (neg2 b475)
  have b122 : ¬ v 122 := u2x0 h.g8.c689 b84
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d10560 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ ¬ v 612 ∨ v 33 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b62 : ¬ v 62 := u3x1 h.g39.c3440 (neg2 b612) b36
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b63 : ¬ v 63 := u10x0 (d10559 v h) b9 (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) b33 (neg2 b34)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b514 : v 514 := u11x10 (d10556 v h) b63 b9 b476 b36 b7 (neg2 b20) (neg2 b378) (neg2 b173) b59 b33
  have b323 : ¬ v 323 := u2x1 h.g29.c2584 (neg2 b514)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b397 : v 397 := u5x3 (d9720 v h) b59 (neg2 b379) b9 b398
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b45 : v 45 := u2x1 h.g24.c2111 (neg2 b397)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  have b475 : v 475 := u4x3 (d10359 v h) b341 b477 b476
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  exact u4x4 (d8733 v h) (neg2 b475) b443 (neg2 b208) (neg2 b173)

theorem d10561 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 378 ∨ ¬ v 173 ∨ ¬ v 612 ∨ v 33 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b59 : ¬ v 59 := u3x1 h.g39.c3437 (neg2 b612) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34)
  have b62 : ¬ v 62 := u3x1 h.g39.c3440 (neg2 b612) b36
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b9 : v 9 := u9x0 (d10560 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) b33 (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b514 : v 514 := u10x9 (d10555 v h) (neg2 b9) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) b33 (neg2 b34)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b323 : ¬ v 323 := u2x1 h.g29.c2584 (neg2 b514)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b374 : v 374 := u5x2 (d10305 v h) b7 (neg2 b378) b375 b373
  have b475 : ¬ v 475 := u4x0 (d8733 v h) b443 (neg2 b208) (neg2 b173)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b293 : ¬ v 293 := u3x1 h.g23.c2059 (neg2 b374) b7
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b341 : ¬ v 341 := u5x1 (d10124 v h) b36 b509 b508 b507
  exact u4x4 (d10359 v h) b341 b477 b476 b475

theorem d10566 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 374 ∨ ¬ v 347 ∨ v 20 ∨ ¬ v 93 ∨ v 443 ∨ v 575 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b444 : ¬ v 444 := u3x0 h.g26.c2303 (neg2 b62) b20
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d10588 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 10 ∨ v 411 ∨ v 413 ∨ ¬ v 138 ∨ ¬ v 21 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b16 : ¬ v 16 := u4x1 h.g2.c193 (neg2 b10) (neg2 b21) (neg2 b24)
  exact u5x5 (d10421 v h) (neg2 b66) b16 b414 b413 b411

theorem d10590 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 375 ∨ v 373 ∨ ¬ v 299 ∨ ¬ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  exact u5x5 (d10306 v h) b9 (neg2 b379) b374 b375 b373

theorem d10598 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 539 ∨ v 540 ∨ ¬ v 323 ∨ ¬ v 84 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 299 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  exact u3x3 h.g31.c2695 (neg2 b542) (neg2 b323) b1

theorem d10605 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 413 ∨ v 60 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d10618 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 414 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d10629 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 576 ∨ v 575 ∨ v 550 ∨ v 578 ∨ v 19 ∨ ¬ v 75 ∨ v 548 ∨ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b86 : ¬ v 86 := u6x2 (d10148 v h) b19 (neg2 b287) b548 b547 b550
  have b93 : ¬ v 93 := u6x5 (d10203 v h) b19 (neg2 b287) b576 b578 b575
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d10645 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 32 ∨ ¬ v 66 ∨ ¬ v 28 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u3x2 h.g35.c3061 (neg2 b576) (neg2 b62)
  have b24 : v 24 := u3x2 h.g35.c3064 (neg2 b576) (neg2 b66)
  exact u4x4 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b28) (neg2 b32)

theorem d10672 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 19 ∨ ¬ v 445 ∨ ¬ v 305 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b22 : v 22 := u3x2 h.g26.c2313 (neg2 b445) (neg2 b305)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b38 : v 38 := u3x2 h.g29.c2565 (neg2 b509) (neg2 b305)
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d10680 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 292 ∨ v 24 ∨ v 89 ∨ ¬ v 365 ∨ v 288 ∨ ¬ v 382 ∨ v 588 ∨ v 587 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b473 : ¬ v 473 := u2x0 h.g27.c2396 b48
  have b96 : ¬ v 96 := u5x2 (d10229 v h) b48 (neg2 b365) b587 b588
  have b61 : v 61 := u5x0 (d9948 v h) (neg2 b382) b24 b473 b474
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  exact u6x6 (d10021 v h) b89 b292 b291 b289 b288 (neg2 b287)

theorem d10691 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b173 : ¬ v 173 := u2x0 h.g41.c3886 (neg2 b241)
  have b172 : ¬ v 172 := u2x0 h.g41.c3878 (neg2 b241)
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d10692 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b173 : ¬ v 173 := u2x0 h.g41.c3887 (neg2 b242)
  have b172 : ¬ v 172 := u2x1 (d4100 v h) (neg2 b242)
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d10696 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 586 ∨ ¬ v 39 ∨ ¬ v 347 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b586 : v 586 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b21 : v 21 := u3x2 h.g32.c2781 (neg2 b550) (neg2 b347)
  have b23 : v 23 := u3x2 h.g32.c2782 (neg2 b550) (neg2 b359)
  exact u4x4 h.g4.c360 (neg2 b21) (neg2 b23) (neg2 b37) (neg2 b39)

theorem d10697 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 292 ∨ v 560 ∨ v 559 ∨ ¬ v 381 ∨ v 172 ∨ v 23 ∨ v 19 ∨ ¬ v 287 ∨ ¬ v 359 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b559 : ¬ v 559 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b470 : ¬ v 470 := u2x0 h.g27.c2387 (neg2 b359)
  have b469 : ¬ v 469 := u2x0 h.g27.c2385 b47
  have b89 : ¬ v 89 := u5x2 (d10172 v h) b47 (neg2 b359) b559 b560
  have b61 : v 61 := u5x0 (d9944 v h) (neg2 b381) b23 b470 b469
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b291 : v 291 := u6x2 (d10021 v h) b89 b292 b289 b288 (neg2 b287)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g16.c1412 (neg2 b291) (neg2 b93) b19

theorem d10698 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 291 ∨ v 89 ∨ v 292 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b289 : ¬ v 289 := u2x0 h.g16.c1395 (neg2 b61)
  exact u6x6 (d10021 v h) b89 b292 b291 b289 b288 (neg2 b287)

theorem d10702 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 458 ∨ ¬ v 173 ∨ ¬ v 47 ∨ ¬ v 39 ∨ ¬ v 378 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  exact u4x4 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b44) (neg2 b47)

theorem d10709 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 598 ∨ ¬ v 21 ∨ v 5 ∨ ¬ v 287 ∨ ¬ v 373 ∨ ¬ v 9 ∨ v 595 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : v 114 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b596 : v 596 := u6x4 (d10244 v h) b5 (neg2 b287) (neg2 b98) b595 b598
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b66 : v 66 := u2x1 h.g37.c3271 (neg2 b596)
  exact u3x3 h.g23.c2055 (neg2 b373) (neg2 b66) b15

theorem d10720 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 42 ∨ ¬ v 2 ∨ ¬ v 9 ∨ v 474 ∨ ¬ v 21 ∨ v 61 ∨ ¬ v 382 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b473 : v 473 := u5x3 (d9948 v h) b61 (neg2 b382) b24 b474
  exact u2x2 h.g27.c2396 (neg2 b473) b48

theorem d10749 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 63 ∨ ¬ v 102 ∨ v 35 ∨ ¬ v 347 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  exact u5x5 (d10273 v h) b35 (neg2 b287) b614 b612 (neg2 b102)

theorem d10751 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 243 ∨ v 311 ∨ ¬ v 347 ∨ v 178 ∨ v 5 ∨ v 177 ∨ ¬ v 93 ∨ v 242 ∨ v 241 ∨ ¬ v 57 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : ¬ v 79 := u2x1 h.g35.c3057 (neg2 b576)
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d10755 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 35 ∨ ¬ v 173 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  exact u4x4 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d10756 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 95 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b206 : ¬ v 206 := u2x1 h.g41.c3846 (neg2 b173)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  exact u3x3 h.g12.c1047 (neg2 b208) (neg2 b95) b36

theorem d10780 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 172 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : ¬ v 69 := u3x0 (d10326 v h) b172 b173
  have b73 : v 73 := u3x0 (d10327 v h) b172 b173
  have b68 : ¬ v 68 := u3x0 (d10328 v h) b172 b173
  exact u4x4 (d10471 v h) (neg2 b73) b17 b68 b69

theorem d10785 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 382 ∨ v 410 ∨ ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 379 ∨ v 398 ∨ v 409 ∨ v 397 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : v 9 := u5x2 (d9720 v h) b59 (neg2 b379) b397 b398
  have b15 : v 15 := u5x4 (d9726 v h) b59 (neg2 b382) b409 b410
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d10797 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 17 ∨ v 68 ∨ v 289 ∨ v 291 ∨ ¬ v 287 ∨ v 292 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b288 : ¬ v 288 := u2x0 h.g16.c1387 (neg2 b66)
  have b89 : v 89 := u6x0 (d10021 v h) b292 b291 b289 b288 (neg2 b287)
  have b75 : v 75 := u2x0 h.g13.c1149 (neg2 b66)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b69 : v 69 := u4x2 (d10404 v h) (neg2 b66) b68 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b43 : v 43 := u3x2 h.g10.c903 (neg2 b172) (neg2 b89)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b19 : v 19 := u7x0 (d10024 v h) (neg2 b86) b292 b291 b289 b288 (neg2 b287)
  exact u4x4 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d10798 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 17 ∨ v 379 ∨ v 289 ∨ v 291 ∨ ¬ v 287 ∨ v 292 ∨ v 288 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : v 89 := u6x0 (d10021 v h) b292 b291 b289 b288 (neg2 b287)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b43 : v 43 := u3x2 h.g10.c903 (neg2 b172) (neg2 b89)
  have b69 : v 69 := u3x1 (d4106 v h) b379 (neg2 b172)
  have b19 : v 19 := u7x0 (d10024 v h) (neg2 b86) b292 b291 b289 b288 (neg2 b287)
  have b41 : ¬ v 41 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b43)
  exact u3x3 h.g7.c627 (neg2 b69) (neg2 b89) b41

theorem d10812 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 299 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g23.c2062 (neg2 b374) (neg2 b311)
  have b9 : v 9 := u3x2 h.g23.c2060 (neg2 b374) (neg2 b299)
  exact u4x4 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37) (neg2 b39)

theorem d10821 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 477 ∨ ¬ v 23 ∨ ¬ v 17 ∨ ¬ v 323 ∨ ¬ v 359 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u4x0 (d10446 v h) (neg2 b323) b477 b476
  have b31 : v 31 := u5x1 (d10364 v h) (neg2 b359) b477 b476 b475
  exact u4x4 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b25) (neg2 b31)

theorem d10822 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 47 ∨ ¬ v 23 ∨ ¬ v 17 ∨ v 63 ∨ ¬ v 33 ∨ v 526 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : ¬ v 44 := u4x2 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b47)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b525 : ¬ v 525 := u2x0 h.g30.c2615 b44
  exact u5x5 (d9984 v h) b63 (neg2 b378) b36 b526 b525

theorem d10824 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 481 ∨ ¬ v 37 ∨ v 494 ∨ v 493 ∨ ¬ v 33 ∨ v 482 ∨ ¬ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u4x1 (d9756 v h) b62 b481 b482
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  exact u4x4 h.g5.c424 (neg2 b25) (neg2 b29) (neg2 b33) (neg2 b37)

theorem d10838 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 23 ∨ v 21 ∨ ¬ v 586 ∨ ¬ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : v 586 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b470 : ¬ v 470 := u2x0 h.g27.c2387 (neg2 b359)
  have b379 : v 379 := u2x0 h.g29.c2532 (neg2 b81)
  have b507 : ¬ v 507 := u2x0 h.g29.c2541 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b381 : v 381 := u2x0 h.g33.c2955 (neg2 b81)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b469 : v 469 := u5x4 (d9944 v h) b61 (neg2 b381) b23 b470
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b47 : v 47 := u2x1 h.g27.c2385 (neg2 b469)
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b39 : v 39 := u5x0 (d10125 v h) (neg2 b359) b509 b508 b507
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b37 : v 37 := u3x2 h.g36.c3160 (neg2 b586) (neg2 b347)
  have b45 : ¬ v 45 := u4x2 h.g6.c528 (neg2 b37) (neg2 b39) (neg2 b47)
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  exact u2x2 h.g27.c2363 (neg2 b461) b45

theorem d10839 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 63 ∨ v 525 ∨ ¬ v 49 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b52 : ¬ v 52 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b49)
  have b526 : v 526 := u5x3 (d9984 v h) b63 (neg2 b378) b36 b525
  exact u2x2 h.g30.c2618 (neg2 b526) b52

theorem d10842 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 299 ∨ ¬ v 61 ∨ v 550 ∨ v 21 ∨ ¬ v 59 ∨ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d10908 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 612 ∨ ¬ v 64 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b616 : v 616 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b38 : v 38 := u3x2 h.g39.c3442 (neg2 b612) (neg2 b64)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b43 : v 43 := u3x2 h.g39.c3480 (neg2 b616) (neg2 b61)
  have b46 : v 46 := u3x2 h.g39.c3483 (neg2 b616) (neg2 b64)
  exact u4x4 h.g6.c520 (neg2 b35) (neg2 b38) (neg2 b43) (neg2 b46)

theorem d10912 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 90 ∨ v 564 ∨ ¬ v 379 ∨ ¬ v 299 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b563 : ¬ v 563 := u3x0 h.g33.c2921 (neg2 b379) b53
  exact u5x5 (d10181 v h) (neg2 b299) b53 (neg2 b90) b564 b563

theorem d10924 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 34 ∨ ¬ v 60 ∨ ¬ v 35 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  exact u4x4 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d10931 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 411 ∨ ¬ v 38 ∨ ¬ v 544 ∨ ¬ v 34 ∨ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b4 : ¬ v 4 := u4x0 h.g2.c235 (neg2 b12) (neg2 b34) (neg2 b38)
  exact u3x3 h.g31.c2721 (neg2 b544) (neg2 b60) b4

theorem d10936 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 4 ∨ v 454 ∨ v 546 ∨ ¬ v 281 ∨ v 543 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b453 : ¬ v 453 := u2x0 h.g26.c2340 (neg2 b281)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b376 : ¬ v 376 := u5x1 (d9928 v h) b61 b453 b18 b454
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d10941 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 542 ∨ v 375 ∨ v 13 ∨ ¬ v 2 ∨ v 124 ∨ v 5 ∨ ¬ v 84 ∨ ¬ v 75 ∨ ¬ v 34 ∨ ¬ v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b539 : ¬ v 539 := u3x0 h.g31.c2675 (neg2 b381) b13
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b373 : v 373 := u5x4 (d10302 v h) b13 (neg2 b381) b374 b375
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b59 : v 59 := u2x1 h.g23.c2047 (neg2 b373)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  have b1 : v 1 := u3x2 h.g31.c2679 (neg2 b540) (neg2 b59)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d10960 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 2 ∨ v 410 ∨ ¬ v 43 ∨ v 59 ∨ ¬ v 382 ∨ ¬ v 34 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g6.c522 (neg2 b35) (neg2 b40) (neg2 b43)
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  exact u2x2 h.g24.c2144 (neg2 b409) b48

theorem d10984 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 13 ∨ ¬ v 23 ∨ v 7 ∨ ¬ v 20 ∨ v 323 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b406 : ¬ v 406 := u2x0 h.g24.c2134 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b405 : v 405 := u5x3 (d9724 v h) b59 (neg2 b381) b406 b13
  have b393 : v 393 := u5x2 (d9718 v h) b59 (neg2 b378) b394 b7
  have b47 : v 47 := u2x1 h.g24.c2133 (neg2 b405)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u4x4 h.g4.c385 (neg2 b20) (neg2 b23) (neg2 b44) (neg2 b47)

theorem d10985 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 11 ∨ ¬ v 84 ∨ v 542 ∨ v 13 ∨ v 540 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b539 : ¬ v 539 := u3x0 h.g31.c2675 (neg2 b381) b13
  have b374 : v 374 := u5x2 (d10302 v h) b13 (neg2 b381) b375 b373
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  exact u3x3 h.g23.c2061 (neg2 b374) (neg2 b305) b11

theorem d10994 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 66 ∨ v 413 ∨ v 411 ∨ ¬ v 365 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  exact u5x5 (d10421 v h) (neg2 b66) b16 b414 b413 b411

theorem d11002 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 138 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr z))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b10 : v 10 := u3x2 h.g13.c1183 (neg2 b243) (neg2 b92)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d11009 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 53 ∨ v 33 ∨ ¬ v 65 ∨ ¬ v 102 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b508 : v 508 := u4x3 (d10463 v h) (neg2 b323) b33 b509
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  exact u4x4 h.g6.c556 (neg2 b37) (neg2 b39) (neg2 b53) (neg2 b55)

theorem d11011 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 11 ∨ v 114 ∨ ¬ v 539 ∨ v 113 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d11015 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ ¬ v 138 ∨ ¬ v 63 ∨ ¬ v 93 ∨ v 578 ∨ v 574 ∨ v 450 ∨ v 418 ∨ v 381 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b571 : ¬ v 571 := u2x0 h.g34.c3000 b381
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b572 : v 572 := u5x2 (d10191 v h) b311 b574 b571 (neg2 b92)
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b10 : v 10 := u3x2 h.g34.c3021 (neg2 b572) (neg2 b63)
  have b21 : v 21 := u3x2 h.g35.c3062 (neg2 b576) (neg2 b63)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b60 : ¬ v 60 := u3x1 h.g34.c3018 (neg2 b572) b4
  have b17 : v 17 := u4x3 (d9742 v h) b61 b449 b450
  have b3 : v 3 := u4x1 (d9728 v h) b60 b418 b417
  exact u4x4 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d11017 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 375 ∨ ¬ v 69 ∨ ¬ v 365 ∨ ¬ v 1 ∨ ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b413 : ¬ v 413 := u4x3 h.g40.c3564 (neg2 b69) (neg2 b137) (neg2 b375)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b414 : v 414 := u5x0 (d10500 v h) b413 (neg2 b375) (neg2 b137) (neg2 b69)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  exact u3x3 h.g25.c2197 (neg2 b414) (neg2 b365) b16

theorem d11018 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 90 ∨ v 377 ∨ v 16 ∨ ¬ v 15 ∨ v 474 ∨ ¬ v 18 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b382 : ¬ v 382 := u3x1 h.g24.c2172 (neg2 b411) b16
  have b2 : v 2 := u3x2 h.g30.c2671 (neg2 b539) (neg2 b376)
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b563 : ¬ v 563 := u3x0 h.g33.c2918 (neg2 b376) b50
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b287 : ¬ v 287 := u5x1 (d10180 v h) b51 (neg2 b90) b564 b563
  exact u2x2 h.g27.c2394 (neg2 b473) b287

theorem d11032 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 84 ∨ v 316 ∨ ¬ v 311 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b312 : ¬ v 312 := u3x0 h.g18.c1569 (neg2 b57) b13
  exact u6x6 (d10050 v h) b13 (neg2 b84) b316 b312 b313 (neg2 b311)

theorem d11034 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 90 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : ¬ v 69 := u3x0 h.g7.c628 (neg2 b90) b49
  exact u5x5 (d10408 v h) b49 (neg2 b77) b68 b69 b70

theorem d11036 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 311 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b312 : ¬ v 312 := u3x0 h.g18.c1569 (neg2 b57) b13
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b316 : v 316 := u6x2 (d10050 v h) b13 (neg2 b84) b312 b313 (neg2 b311)
  have b98 : ¬ v 98 := u3x1 h.g18.c1599 (neg2 b316) b13
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b374 : ¬ v 374 := u3x0 h.g23.c2062 (neg2 b311) b13
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b3 : ¬ v 3 := u4x0 h.g3.c286 (neg2 b14) (neg2 b49) (neg2 b55)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b51 : ¬ v 51 := u4x2 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b55)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b39 : v 39 := u3x2 h.g18.c1603 (neg2 b316) (neg2 b102)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b33 : ¬ v 33 := u4x0 h.g6.c538 (neg2 b39) (neg2 b49) (neg2 b55)
  have b35 : ¬ v 35 := u4x2 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b39)
  have b38 : ¬ v 38 := u4x2 h.g3.c250 (neg2 b12) (neg2 b14) (neg2 b39)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b123 : v 123 := u6x4 (d9796 v h) b58 (neg2 b75) b124 b33 b122
  have b91 : v 91 := u2x1 h.g8.c692 (neg2 b123)
  have b2 : v 2 := u3x2 h.g9.c768 (neg2 b138) (neg2 b91)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b375 : v 375 := u5x3 (d10303 v h) b11 (neg2 b380) b374 b373
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b287 : ¬ v 287 := u7x6 (d10027 v h) b51 (neg2 b90) b292 b291 b289 b288
  have b23 : ¬ v 23 := u4x3 h.g2.c194 (neg2 b12) (neg2 b14) (neg2 b22)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  exact u4x4 (d10440 v h) b17 (neg2 b323) b445 b444

theorem d11037 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 323 ∨ v 413 ∨ v 14 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  exact u5x5 (d10420 v h) (neg2 b65) b14 b414 b413 b411

theorem d11038 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b167 : ¬ v 167 := u2x0 h.g10.c856 (neg2 b90)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b312 : ¬ v 312 := u3x0 h.g18.c1569 (neg2 b57) b13
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b469 : ¬ v 469 := u2x0 h.g27.c2384 (neg2 b311)
  have b316 : v 316 := u6x2 (d10050 v h) b13 (neg2 b84) b312 b313 (neg2 b311)
  have b374 : ¬ v 374 := u3x0 h.g23.c2062 (neg2 b311) b13
  have b98 : ¬ v 98 := u3x1 h.g18.c1599 (neg2 b316) b13
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b14 : ¬ v 14 := u6x0 (d11036 v h) (neg2 b311) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b413 : ¬ v 413 := u3x0 h.g24.c2188 (neg2 b311) b14
  have b99 : ¬ v 99 := u3x1 h.g18.c1600 (neg2 b316) b14
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b2 : v 2 := u6x4 (d9808 v h) b78 (neg2 b57) b144 b143 b142
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b137 : ¬ v 137 := u3x0 h.g8.c766 (neg2 b90) b50
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b92 : v 92 := u2x1 h.g10.c858 (neg2 b168)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b39 : v 39 := u3x2 h.g18.c1603 (neg2 b316) (neg2 b102)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b33 : ¬ v 33 := u4x0 h.g6.c538 (neg2 b39) (neg2 b49) (neg2 b55)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b375 : v 375 := u5x3 (d10303 v h) b11 (neg2 b380) b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b3 : v 3 := u5x0 (d11037 v h) (neg2 b323) b413 b14 (neg2 b65)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b23 : v 23 := u5x2 (d9947 v h) (neg2 b65) b377 b470 b469
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c362 (neg2 b22) (neg2 b23) (neg2 b38) (neg2 b39)

theorem d11039 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 3 ∨ v 14 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b316 : v 316 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b167 : ¬ v 167 := u2x0 h.g10.c856 (neg2 b90)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b98 : ¬ v 98 := u3x1 h.g18.c1599 (neg2 b316) b13
  have b99 : ¬ v 99 := u3x1 h.g18.c1600 (neg2 b316) b14
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b2 : v 2 := u6x4 (d9808 v h) b78 (neg2 b57) b144 b143 b142
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b137 : ¬ v 137 := u3x0 h.g8.c766 (neg2 b90) b50
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b92 : v 92 := u2x1 h.g10.c858 (neg2 b168)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b39 : v 39 := u3x2 h.g18.c1603 (neg2 b316) (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b33 : ¬ v 33 := u4x0 h.g6.c538 (neg2 b39) (neg2 b49) (neg2 b55)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b23 : v 23 := u3x2 h.g18.c1601 (neg2 b316) (neg2 b100)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g4.c362 (neg2 b22) (neg2 b23) (neg2 b38) (neg2 b39)

theorem d11040 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 576 ∨ v 17 ∨ ¬ v 3 ∨ v 218 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d11041 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 49 ∨ ¬ v 90 ∨ ¬ v 84 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  exact u4x4 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49) (neg2 b50)

theorem d11042 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 3 ∨ v 218 ∨ ¬ v 6 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b17 : v 17 := u7x2 (d11040 v h) (neg2 b6) (neg2 b576) (neg2 b3) b218 b13 (neg2 b539)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d11043 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 14 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b137 : ¬ v 137 := u5x0 (d11041 v h) (neg2 b49) (neg2 b90) (neg2 b84) (neg2 b1)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b316 : ¬ v 316 := u7x0 (d11039 v h) (neg2 b3) b14 (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b576 : ¬ v 576 := u6x0 (d11042 v h) (neg2 b3) b218 (neg2 b6) b13 (neg2 b539)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b364 : v 364 := u10x2 (d6587 v h) (neg2 b84) b316 b313 b361 b13 b575 b576 (neg2 b61) (neg2 b93)
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b23 : v 23 := u3x2 h.g22.c1973 (neg2 b364) (neg2 b100)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  exact u4x4 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b53) (neg2 b55)

theorem d11044 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 3 ∨ v 14 ∨ v 137 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b414 : ¬ v 414 := u3x0 h.g25.c2196 (neg2 b359) b14
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b364 : v 364 := u6x2 (d10106 v h) b13 (neg2 b84) (neg2 b359) b361 b360
  have b413 : v 413 := u5x3 (d10420 v h) (neg2 b65) b14 b414 b411
  have b98 : ¬ v 98 := u3x1 h.g22.c1971 (neg2 b364) b13
  have b99 : ¬ v 99 := u3x1 h.g22.c1972 (neg2 b364) b14
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b2 : v 2 := u6x4 (d9808 v h) b78 (neg2 b57) b144 b143 b142
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  exact u2x2 h.g7.c663 (neg2 b112) b22

theorem d11045 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 572 ∨ v 3 ∨ v 108 ∨ v 137 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b60 : ¬ v 60 := u3x1 h.g34.c3018 (neg2 b572) b4
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b2 : v 2 := u3x2 h.g30.c2671 (neg2 b539) (neg2 b376)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d11046 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 2 ∨ ¬ v 572 ∨ ¬ v 18 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b8 : ¬ v 8 := u4x0 h.g2.c188 (neg2 b12) (neg2 b20) (neg2 b22)
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b62 : ¬ v 62 := u3x1 h.g34.c3020 (neg2 b572) b8
  exact u2x2 h.g27.c2401 b378 b62

theorem d11047 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 61 ∨ v 291 ∨ ¬ v 576 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 207 ∨ ¬ v 90 ∨ v 288 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b5 : v 5 := u3x2 h.g30.c2672 (neg2 b539) (neg2 b377)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b62 : ¬ v 62 := u3x1 h.g35.c3061 (neg2 b576) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b7 : v 7 := u3x2 h.g30.c2673 (neg2 b539) (neg2 b378)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b458 : ¬ v 458 := u2x0 h.g27.c2355 b52
  have b287 : ¬ v 287 := u7x6 (d10027 v h) b51 (neg2 b90) b292 b291 b289 b288
  have b457 : v 457 := u5x3 (d9932 v h) b61 (neg2 b378) b20 b458
  exact u2x2 h.g26.c2350 (neg2 b457) b287

theorem d11048 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 572 ∨ v 3 ∨ v 108 ∨ v 137 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b98 : ¬ v 98 := u2x1 h.g12.c1068 (neg2 b214)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  exact u7x7 (d11046 v h) (neg2 b20) (neg2 b12) (neg2 b22) (neg2 b2) (neg2 b572) (neg2 b18) (neg2 b539)

theorem d11049 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 20 ∨ ¬ v 572 ∨ v 137 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b376 : ¬ v 376 := u3x1 h.g30.c2671 (neg2 b539) b2
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b4 : v 4 := u3x2 h.g34.c3018 (neg2 b572) (neg2 b60)
  have b8 : ¬ v 8 := u4x1 h.g2.c177 (neg2 b4) (neg2 b18) (neg2 b20)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  exact u5x5 (d10320 v h) (neg2 b99) b8 b208 b207 b206

theorem d11050 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b311 : ¬ v 311 := u5x0 (d11038 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b137 : ¬ v 137 := u5x0 (d11041 v h) (neg2 b49) (neg2 b90) (neg2 b84) (neg2 b1)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b571 : ¬ v 571 := u2x0 h.g34.c3000 b381
  have b108 : ¬ v 108 := u2x0 h.g7.c652 b14
  have b3 : ¬ v 3 := u6x0 (d11043 v h) b14 (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b359 : ¬ v 359 := u6x0 (d11044 v h) b3 b14 b137 b13 (neg2 b539)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b572 : v 572 := u5x2 (d10191 v h) b311 b574 b571 (neg2 b92)
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b19 : ¬ v 19 := u7x0 (d11045 v h) (neg2 b572) b3 b108 b137 b13 (neg2 b539)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b20 : v 20 := u10x0 (d11047 v h) b61 b291 (neg2 b576) (neg2 b102) (neg2 b93) b207 (neg2 b90) b288 (neg2 b539)
  have b2 : v 2 := u6x0 (d11049 v h) (neg2 b20) (neg2 b572) b137 b13 (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  exact u9x9 (d11048 v h) (neg2 b2) b17 (neg2 b20) (neg2 b572) b3 b108 b137 b13 (neg2 b539)

theorem d11051 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 208 ∨ ¬ v 55 ∨ ¬ v 102 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b364 : v 364 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b52 : v 52 := u5x0 (d10315 v h) (neg2 b104) b208 b207 b206
  exact u4x4 h.g6.c553 (neg2 b36) (neg2 b39) (neg2 b52) (neg2 b55)

theorem d11052 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 2 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b137 : ¬ v 137 := u5x0 (d11041 v h) (neg2 b49) (neg2 b90) (neg2 b84) (neg2 b1)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b14 : v 14 := u5x0 (d11050 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b3 : ¬ v 3 := u4x0 h.g3.c286 (neg2 b14) (neg2 b49) (neg2 b55)
  have b311 : ¬ v 311 := u5x0 (d11038 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b19 : ¬ v 19 := u7x0 (d11045 v h) (neg2 b572) b3 b108 b137 b13 (neg2 b539)
  have b20 : ¬ v 20 := u9x2 (d11048 v h) (neg2 b2) b17 (neg2 b572) b3 b108 b137 b13 (neg2 b539)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b364 : ¬ v 364 := u6x0 (d11051 v h) b208 (neg2 b55) (neg2 b102) b207 b206
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  exact u10x10 (d11047 v h) b20 b61 b291 (neg2 b576) (neg2 b102) (neg2 b93) b207 (neg2 b90) b288 (neg2 b539)

theorem d11053 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b14 : v 14 := u5x0 (d11050 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b3 : ¬ v 3 := u4x0 h.g3.c286 (neg2 b14) (neg2 b49) (neg2 b55)
  have b311 : ¬ v 311 := u5x0 (d11038 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : ¬ v 137 := u5x0 (d11041 v h) (neg2 b49) (neg2 b90) (neg2 b84) (neg2 b1)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b571 : ¬ v 571 := u2x0 h.g34.c3000 b381
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b572 : ¬ v 572 := u6x0 (d11052 v h) (neg2 b2) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  have b364 : v 364 := u6x2 (d10106 v h) b13 (neg2 b84) (neg2 b359) b361 b360
  have b98 : ¬ v 98 := u3x1 h.g22.c1971 (neg2 b364) b13
  have b208 : v 208 := u6x1 (d11051 v h) (neg2 b364) (neg2 b55) (neg2 b102) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b25 : v 25 := u9x6 (d7688 v h) b98 b3 b118 b108 b58 (neg2 b6) (neg2 b65) (neg2 b27)
  exact u4x4 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25) (neg2 b26)

theorem d11054 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b137 : ¬ v 137 := u5x0 (d11041 v h) (neg2 b49) (neg2 b90) (neg2 b84) (neg2 b1)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b272 : ¬ v 272 := u2x0 h.g14.c1270 (neg2 b90)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b571 : ¬ v 571 := u2x0 h.g34.c3000 b381
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b311 : ¬ v 311 := u5x0 (d11038 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b14 : v 14 := u5x0 (d11050 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b2 : ¬ v 2 := u5x0 (d11053 v h) (neg2 b55) (neg2 b90) b13 (neg2 b539)
  have b376 : ¬ v 376 := u3x1 h.g30.c2671 (neg2 b539) b2
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b15 : v 15 := u2x1 h.g9.c793 (neg2 b144)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b53 : ¬ v 53 := u4x2 h.g3.c304 (neg2 b10) (neg2 b14) (neg2 b55)
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b273 : v 273 := u6x2 (d9900 v h) b81 (neg2 b77) b272 b53 b274
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b95 : v 95 := u2x1 h.g14.c1272 (neg2 b273)
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b34 : v 34 := u3x2 h.g9.c771 (neg2 b138) (neg2 b95)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b572 : v 572 := u5x2 (d10191 v h) b311 b574 b571 (neg2 b92)
  exact u3x3 h.g34.c3018 (neg2 b572) (neg2 b60) b4

theorem d11055 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 273 ∨ v 203 ∨ ¬ v 6 ∨ v 243 ∨ ¬ v 49 ∨ v 272 ∨ v 202 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b15 : v 15 := u2x1 h.g9.c793 (neg2 b144)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b204 : ¬ v 204 := u2x0 h.g11.c1001 b56
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b53 : v 53 := u6x4 (d9900 v h) b81 (neg2 b77) b273 b272 b274
  exact u4x4 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b51) (neg2 b53)

theorem d11056 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b202 : ¬ v 202 := u2x0 h.g11.c994 (neg2 b90)
  have b167 : ¬ v 167 := u2x0 h.g10.c856 (neg2 b90)
  have b272 : ¬ v 272 := u2x0 h.g14.c1270 (neg2 b90)
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b137 : ¬ v 137 := u5x0 (d11041 v h) (neg2 b49) (neg2 b90) (neg2 b84) (neg2 b1)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b55 : ¬ v 55 := u4x0 (d11054 v h) (neg2 b90) b13 (neg2 b539)
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b273 : ¬ v 273 := u2x0 h.g14.c1274 b55
  have b144 : ¬ v 144 := u9x0 (d11055 v h) b273 b203 (neg2 b6) b243 (neg2 b49) b272 b202 (neg2 b539)
  have b2 : v 2 := u6x4 (d9808 v h) b78 (neg2 b57) b144 b143 b142
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b169 : v 169 := u6x3 (d9828 v h) b78 (neg2 b77) b168 b167 b50
  have b56 : v 56 := u2x1 h.g10.c863 (neg2 b169)
  have b99 : v 99 := u2x1 h.g10.c861 (neg2 b169)
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d11057 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 10 ∨ ¬ v 6 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d11058 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 50 ∨ ¬ v 49 ∨ v 202 ∨ ¬ v 6 ∨ v 55 ∨ ¬ v 69 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b169 : ¬ v 169 := u2x0 h.g10.c863 b56
  have b204 : ¬ v 204 := u2x0 h.g11.c1001 b56
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b85 : v 85 := u2x1 h.g9.c855 (neg2 b167)
  have b3 : ¬ v 3 := u4x0 h.g3.c282 (neg2 b6) (neg2 b49) (neg2 b51)
  exact u3x3 h.g7.c623 (neg2 b69) (neg2 b85) b3

theorem d11059 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 138 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b56 : v 56 := u8x0 (d11058 v h) b50 (neg2 b49) b202 (neg2 b6) b55 (neg2 b69) (neg2 b539)
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b204 : v 204 := u6x3 (d9852 v h) b79 (neg2 b77) b203 b202 b51
  exact u2x2 h.g11.c999 (neg2 b204) b100

theorem d11060 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 138 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b10 : ¬ v 10 := u5x1 (d11057 v h) b15 (neg2 b6) b13 (neg2 b539)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d11061 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 22 ∨ ¬ v 15 ∨ v 49 ∨ ¬ v 18 ∨ ¬ v 2 ∨ v 133 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b50)
  have b134 : ¬ v 134 := u2x0 h.g8.c725 b56
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  exact u6x6 (d9804 v h) b58 (neg2 b77) b132 b133 b49 b134

theorem d11062 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 50 ∨ v 606 ∨ ¬ v 22 ∨ v 321 ∨ ¬ v 15 ∨ v 49 ∨ v 202 ∨ v 603 ∨ ¬ v 6 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b133 : ¬ v 133 := u2x0 h.g8.c722 b55
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b134 : ¬ v 134 := u2x0 h.g8.c725 b56
  have b169 : ¬ v 169 := u2x0 h.g10.c863 b56
  have b204 : ¬ v 204 := u2x0 h.g11.c1001 b56
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b85 : v 85 := u2x1 h.g9.c855 (neg2 b167)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b51) (neg2 b54)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  exact u5x5 (d10255 v h) b317 (neg2 b100) b604 b603 b606

theorem d11063 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 15 ∨ ¬ v 6 ∨ v 253 ∨ v 218 ∨ v 243 ∨ ¬ v 173 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b5 : ¬ v 5 := u4x0 h.g1.c158 (neg2 b15) (neg2 b51) (neg2 b56)
  have b16 : ¬ v 16 := u4x1 h.g3.c298 (neg2 b6) (neg2 b51) (neg2 b56)
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b51) (neg2 b54)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d11064 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 11 ∨ v 450 ∨ v 418 ∨ ¬ v 138 ∨ ¬ v 2 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b104 : ¬ v 104 := u2x1 h.g11.c1000 (neg2 b204)
  have b100 : v 100 := u2x1 h.g11.c999 (neg2 b204)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b311 : ¬ v 311 := u3x1 h.g23.c2062 (neg2 b374) b13
  exact u10x10 (d11015 v h) b311 (neg2 b138) (neg2 b63) (neg2 b93) b578 b574 b450 b418 b381 (neg2 b275)

theorem d11065 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b133 : ¬ v 133 := u2x0 h.g8.c722 b55
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b18 : v 18 := u2x0 (d9644 v h) (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b49 : ¬ v 49 := u6x0 (d11059 v h) (neg2 b138) (neg2 b2) b55 b13 (neg2 b539)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b15 : v 15 := u6x0 (d11060 v h) (neg2 b138) (neg2 b2) b55 b13 (neg2 b539)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b50 : ¬ v 50 := u8x0 (d11061 v h) (neg2 b22) (neg2 b15) b49 (neg2 b18) (neg2 b2) b133 (neg2 b539)
  have b56 : v 56 := u13x0 (d11062 v h) b50 b606 (neg2 b22) b321 (neg2 b15) b49 b202 b603 (neg2 b6) b55 b13 (neg2 b539)
  have b204 : ¬ v 204 := u8x0 (d11064 v h) b11 b450 b418 (neg2 b138) (neg2 b2) b13 (neg2 b539)
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b5 : ¬ v 5 := u4x0 h.g1.c158 (neg2 b15) (neg2 b51) (neg2 b56)
  have b54 : ¬ v 54 := u11x1 (d11063 v h) (neg2 b51) (neg2 b56) (neg2 b15) (neg2 b6) b253 b218 b243 (neg2 b173) b13 (neg2 b539)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b134 : v 134 := u6x5 (d9804 v h) b58 (neg2 b77) b132 b133 b49
  exact u2x2 h.g8.c723 (neg2 b134) b98

theorem d11066 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 11 ∨ ¬ v 18 ∨ ¬ v 102 ∨ v 619 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 620 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b576 : ¬ v 576 := u3x0 h.g35.c3064 (neg2 b66) b24
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  exact u3x3 h.g23.c2062 (neg2 b374) (neg2 b311) b13

theorem d11067 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 102 ∨ ¬ v 51 ∨ ¬ v 22 ∨ v 619 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 620 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x0 (d10780 v h) b172 b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b15 : ¬ v 15 := u10x0 (d11066 v h) b11 (neg2 b18) (neg2 b102) b619 (neg2 b85) (neg2 b2) b620 b13 (neg2 b539)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b104 : ¬ v 104 := u6x2 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b173) (neg2 b69) (neg2 b9)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b444 : v 444 := u12x4 (d5727 v h) b19 b337 b289 b443 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  exact u8x8 (d6313 v h) b21 b136 b507 (neg2 b444) b6 b19 (neg2 b18) b10

theorem d11068 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ v 578 ∨ v 328 ∨ v 11 ∨ ¬ v 93 ∨ v 450 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b449 : ¬ v 449 := u2x0 h.g26.c2329 (neg2 b275)
  have b576 : v 576 := u5x2 (d10482 v h) (neg2 b275) b17 b578 (neg2 b93)
  have b61 : v 61 := u4x0 (d9742 v h) b449 b450 b17
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d11069 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 11 ∨ v 333 ∨ v 285 ∨ ¬ v 173 ∨ v 243 ∨ ¬ v 51 ∨ ¬ v 22 ∨ v 49 ∨ ¬ v 85 ∨ ¬ v 2 ∨ v 168 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b104 : ¬ v 104 := u6x2 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b173) (neg2 b69) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b51) (neg2 b54)
  have b17 : v 17 := u9x0 (d11068 v h) b19 b578 b328 b11 (neg2 b93) b450 b13 (neg2 b539)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b299 : ¬ v 299 := u7x2 (d10037 v h) b10 (neg2 b85) b301 b300 b303 b304
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  exact u5x5 (d10426 v h) (neg2 b63) b10 b414 b413 b411

theorem d11070 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 104 ∨ ¬ v 15 ∨ ¬ v 93 ∨ v 18 ∨ ¬ v 102 ∨ ¬ v 22 ∨ ¬ v 85 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : ¬ v 104 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b24 : ¬ v 24 := u4x3 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b576 : ¬ v 576 := u3x0 h.g35.c3064 (neg2 b66) b24
  have b413 : v 413 := u5x3 (d10421 v h) (neg2 b66) b16 b414 b411
  have b281 : ¬ v 281 := u6x0 (d10200 v h) b18 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d11071 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 15 ∨ ¬ v 51 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b134 : v 134 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b56 : v 56 := u2x1 h.g8.c725 (neg2 b134)
  have b98 : v 98 := u2x1 h.g8.c723 (neg2 b134)
  have b5 : ¬ v 5 := u4x0 h.g1.c158 (neg2 b15) (neg2 b51) (neg2 b56)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d11072 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 11 ∨ v 18 ∨ v 4 ∨ ¬ v 137 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b375 : ¬ v 375 := u5x2 (d10500 v h) b414 b413 (neg2 b137) (neg2 b69)
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d11073 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 11 ∨ ¬ v 137 ∨ v 373 ∨ ¬ v 69 ∨ ¬ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b375 : ¬ v 375 := u5x2 (d10500 v h) b414 b413 (neg2 b137) (neg2 b69)
  exact u5x5 (d10303 v h) b11 (neg2 b380) b374 b375 b373

theorem d11074 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 5 ∨ ¬ v 54 ∨ ¬ v 173 ∨ v 18 ∨ v 243 ∨ ¬ v 51 ∨ ¬ v 22 ∨ v 619 ∨ v 4 ∨ ¬ v 85 ∨ v 55 ∨ v 381 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b620 : ¬ v 620 := u3x0 h.g40.c3526 (neg2 b65) b55
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b334 : v 334 := u7x2 (d10071 v h) b4 (neg2 b85) b331 (neg2 b329) b333 b330
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b311 : ¬ v 311 := u5x1 (d10290 v h) b55 (neg2 b104) b620 b619
  have b9 : ¬ v 9 := u6x5 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b104) (neg2 b173) (neg2 b69)
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b53) (neg2 b54)
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  exact u2x2 h.g29.c2527 b379 b63

theorem d11075 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 243 ∨ ¬ v 51 ∨ ¬ v 22 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b620 : ¬ v 620 := u3x0 h.g40.c3526 (neg2 b65) b55
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b18 : ¬ v 18 := u10x0 (d11067 v h) (neg2 b102) (neg2 b51) (neg2 b22) b619 (neg2 b85) (neg2 b2) b620 b13 (neg2 b539)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b133 : ¬ v 133 := u2x0 h.g8.c722 b55
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b15 : v 15 := u14x0 (d11069 v h) b11 b333 b285 (neg2 b173) b243 (neg2 b51) (neg2 b22) b49 (neg2 b85) (neg2 b2) b168 b13 (neg2 b539)
  have b134 : ¬ v 134 := u5x0 (d11071 v h) (neg2 b15) (neg2 b51) b13 (neg2 b539)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b51) (neg2 b54)
  have b100 : ¬ v 100 := u7x0 (d11072 v h) b11 b18 b4 (neg2 b137) b13 (neg2 b539)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b329 : ¬ v 329 := u14x0 (d11074 v h) (neg2 b5) (neg2 b54) (neg2 b173) b18 b243 (neg2 b51) (neg2 b22) b619 b4 (neg2 b85) b55 b381 (neg2 b539)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u7x1 (d11073 v h) b414 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b104 : ¬ v 104 := u5x2 (d10291 v h) (neg2 b281) b50 b620 b619
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b17 : ¬ v 17 := u10x0 (d11070 v h) b104 (neg2 b15) (neg2 b93) b18 (neg2 b102) (neg2 b22) (neg2 b85) b13 (neg2 b539)
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b578 : v 578 := u9x2 (d11068 v h) b17 b19 b328 b11 (neg2 b93) b450 b13 (neg2 b539)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d11076 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ v 243 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 3 ∨ ¬ v 2 ∨ v 55 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b133 : ¬ v 133 := u2x0 h.g8.c722 b55
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b134 : v 134 := u6x5 (d9804 v h) b58 (neg2 b77) b132 b133 b49
  have b169 : v 169 := u6x3 (d9828 v h) b78 (neg2 b77) b168 b167 b50
  have b98 : v 98 := u2x1 h.g8.c723 (neg2 b134)
  have b99 : v 99 := u2x1 h.g10.c861 (neg2 b169)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d11077 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 51 ∨ v 202 ∨ ¬ v 22 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b620 : ¬ v 620 := u3x0 h.g40.c3526 (neg2 b65) b55
  have b133 : ¬ v 133 := u2x0 h.g8.c722 b55
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b18 : ¬ v 18 := u10x0 (d11067 v h) (neg2 b102) (neg2 b51) (neg2 b22) b619 (neg2 b85) (neg2 b2) b620 b13 (neg2 b539)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b11 : v 11 := u9x0 (d11075 v h) b243 (neg2 b51) (neg2 b22) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b5 : ¬ v 5 := u9x0 (d11076 v h) (neg2 b11) b243 (neg2 b51) b49 (neg2 b3) (neg2 b2) b55 (neg2 b539)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b134 : ¬ v 134 := u5x0 (d11071 v h) (neg2 b15) (neg2 b51) b13 (neg2 b539)
  have b24 : ¬ v 24 := u4x3 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b22)
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b56 : ¬ v 56 := u4x3 h.g2.c167 (neg2 b11) (neg2 b15) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b54)
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b6 : ¬ v 6 := u13x9 (d11062 v h) b56 b50 b606 (neg2 b22) b321 (neg2 b15) b49 b202 b603 b55 b13 (neg2 b539)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u5x5 (d10427 v h) (neg2 b61) b6 b414 b413 b411

theorem d11078 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 179 ∨ ¬ v 243 ∨ ¬ v 22 ∨ ¬ v 84 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10333 v h) b5 b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b25 : ¬ v 25 := u4x0 h.g5.c422 (neg2 b27) (neg2 b33) (neg2 b35)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d11079 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 243 ∨ ¬ v 51 ∨ ¬ v 22 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b620 : ¬ v 620 := u3x0 h.g40.c3526 (neg2 b65) b55
  have b133 : ¬ v 133 := u2x0 h.g8.c722 b55
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b134 : ¬ v 134 := u5x0 (d11071 v h) (neg2 b15) (neg2 b51) b13 (neg2 b539)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b5 : v 5 := u6x0 (d11078 v h) (neg2 b179) (neg2 b243) (neg2 b22) (neg2 b84) (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b11 : ¬ v 11 := u4x1 h.g1.c156 (neg2 b5) (neg2 b51) (neg2 b54)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b18 : v 18 := u7x2 (d11072 v h) (neg2 b100) b11 b4 (neg2 b137) b13 (neg2 b539)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b102 : ¬ v 102 := u10x1 (d11067 v h) (neg2 b18) (neg2 b51) (neg2 b22) b619 (neg2 b85) (neg2 b2) b620 b13 (neg2 b539)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  exact u2x2 h.g13.c1205 (neg2 b249) b102

theorem d11080 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 202 ∨ ¬ v 22 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b243 : v 243 := u9x0 (d11077 v h) (neg2 b51) b202 (neg2 b22) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b179 : ¬ v 179 := u9x0 (d11079 v h) (neg2 b243) (neg2 b51) (neg2 b22) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b102 : v 102 := u2x1 h.g13.c1205 (neg2 b249)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d11081 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 20 ∨ ¬ v 173 ∨ ¬ v 5 ∨ ¬ v 22 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b9 : ¬ v 9 := u4x2 (d4744 v h) (neg2 b243) (neg2 b5) (neg2 b173)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b102 : v 102 := u2x1 h.g13.c1205 (neg2 b249)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d11082 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 243 ∨ ¬ v 204 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : v 100 := u2x1 h.g11.c999 (neg2 b204)
  have b56 : v 56 := u2x1 h.g11.c1001 (neg2 b204)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b620 : ¬ v 620 := u3x0 h.g40.c3526 (neg2 b65) b55
  have b133 : ¬ v 133 := u2x0 h.g8.c722 b55
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b11 : ¬ v 11 := u4x0 h.g2.c167 (neg2 b15) (neg2 b54) (neg2 b56)
  have b18 : v 18 := u7x2 (d11072 v h) (neg2 b100) b11 b4 (neg2 b137) b13 (neg2 b539)
  exact u10x10 (d11066 v h) (neg2 b15) b11 (neg2 b18) (neg2 b102) b619 (neg2 b85) (neg2 b2) b620 b13 (neg2 b539)

theorem d11083 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 204 ∨ ¬ v 22 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b100 : v 100 := u2x1 h.g11.c999 (neg2 b204)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b9 : v 9 := u8x0 (d11082 v h) b243 (neg2 b204) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  exact u7x7 (d11072 v h) (neg2 b100) b11 b18 b4 (neg2 b137) b13 (neg2 b539)

theorem d11084 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 243 ∨ ¬ v 100 ∨ ¬ v 22 ∨ ¬ v 137 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  exact u7x7 (d11081 v h) (neg2 b243) (neg2 b20) (neg2 b173) (neg2 b5) (neg2 b22) b13 (neg2 b539)

theorem d11085 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 22 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b100 : v 100 := u2x1 h.g11.c999 (neg2 b204)
  have b243 : v 243 := u8x0 (d11083 v h) (neg2 b204) (neg2 b22) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b5 : ¬ v 5 := u7x0 (d11084 v h) (neg2 b243) (neg2 b100) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  exact u6x6 (d11078 v h) b5 (neg2 b179) (neg2 b243) (neg2 b22) (neg2 b84) (neg2 b539)

theorem d11086 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 243 ∨ ¬ v 22 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  exact u6x6 (d11078 v h) b5 (neg2 b179) (neg2 b243) (neg2 b22) (neg2 b84) (neg2 b539)

theorem d11087 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 22 ∨ ¬ v 137 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b5 : v 5 := u5x0 (d11086 v h) (neg2 b243) (neg2 b22) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b20 : ¬ v 20 := u7x1 (d11081 v h) (neg2 b243) (neg2 b173) (neg2 b5) (neg2 b22) b13 (neg2 b539)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  exact u3x3 h.g12.c1046 (neg2 b208) (neg2 b93) b20

theorem d11088 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 69 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g8.c762 (neg2 b137) (neg2 b86)
  have b17 : v 17 := u3x2 h.g7.c624 (neg2 b69) (neg2 b86)
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d11089 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b204 : ¬ v 204 := u7x0 (d11085 v h) (neg2 b22) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b51 : ¬ v 51 := u8x0 (d11080 v h) b202 (neg2 b22) b49 (neg2 b2) b55 b13 (neg2 b539)
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d11090 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 51 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u6x0 (d11089 v h) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b114 : v 114 := u6x2 (d9788 v h) b58 (neg2 b73) b113 b17 b112
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b249 : ¬ v 249 := u2x0 h.g13.c1206 (neg2 b98)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b364 : ¬ v 364 := u3x0 h.g22.c1971 (neg2 b98) b13
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b104 : ¬ v 104 := u6x2 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b173) (neg2 b69) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b11 : ¬ v 11 := u9x1 (d11076 v h) (neg2 b5) b243 (neg2 b51) b49 (neg2 b3) (neg2 b2) b55 (neg2 b539)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  exact u9x9 (d11068 v h) b17 b19 b578 b328 b11 (neg2 b93) b450 b13 (neg2 b539)

theorem d11091 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b22 : ¬ v 22 := u6x0 (d11089 v h) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b443 : ¬ v 443 := u3x0 h.g26.c2296 (neg2 b380) b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b18 : ¬ v 18 := u7x0 (d11090 v h) (neg2 b51) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b100 : ¬ v 100 := u2x1 h.g9.c806 (neg2 b149)
  have b334 : ¬ v 334 := u3x0 h.g19.c1745 (neg2 b99) b4
  have b286 : ¬ v 286 := u3x0 h.g15.c1373 (neg2 b99) b4
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b243 : v 243 := u9x2 (d11076 v h) (neg2 b5) (neg2 b11) (neg2 b51) b49 (neg2 b3) (neg2 b2) b55 (neg2 b539)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  exact u4x4 (d10755 v h) (neg2 b243) (neg2 b35) (neg2 b173) (neg2 b19)

theorem d11092 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b22 : ¬ v 22 := u6x0 (d11089 v h) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b51 : ¬ v 51 := u6x0 (d11091 v h) b49 (neg2 b2) b55 b13 (neg2 b539)
  have b204 : v 204 := u6x3 (d9852 v h) b79 (neg2 b77) b203 b202 b51
  have b100 : v 100 := u2x1 h.g11.c999 (neg2 b204)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b17 : v 17 := u6x4 (d9788 v h) b58 (neg2 b73) b114 b113 b112
  have b18 : v 18 := u6x5 (d9812 v h) b78 (neg2 b73) b149 b147 b148
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d11093 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 49 ∨ ¬ v 173 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b56 : v 56 := u2x1 h.g11.c1001 (neg2 b204)
  have b100 : v 100 := u2x1 h.g11.c999 (neg2 b204)
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  exact u5x5 (d10006 v h) (neg2 b100) b21 b243 b242 b241

theorem d11094 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 55 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b168 : ¬ v 168 := u2x0 h.g10.c860 b55
  have b203 : ¬ v 203 := u2x0 h.g11.c998 b55
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b138 : ¬ v 138 := u5x0 (d11065 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b202 : ¬ v 202 := u2x0 h.g11.c993 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10325 v h) (neg2 b137) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b49 : v 49 := u5x0 (d11092 v h) (neg2 b2) b55 b13 (neg2 b539)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b204 : ¬ v 204 := u5x0 (d11093 v h) (neg2 b49) (neg2 b173) b13 (neg2 b539)
  have b51 : v 51 := u6x5 (d9852 v h) b79 (neg2 b77) b203 b204 b202
  have b5 : ¬ v 5 := u4x1 h.g1.c142 (neg2 b1) (neg2 b49) (neg2 b51)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b169 : ¬ v 169 := u2x0 h.g10.c863 b56
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b18 : v 18 := u7x2 (d11072 v h) (neg2 b100) b11 b4 (neg2 b137) b13 (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b51) (neg2 b54)
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  exact u5x5 (d10255 v h) b317 (neg2 b100) b604 b603 b606

theorem d11095 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 207 ∨ ¬ v 92 ∨ ¬ v 99 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b208 : v 208 := u5x2 (d10320 v h) (neg2 b99) b8 b207 b206
  exact u3x3 h.g12.c1045 (neg2 b208) (neg2 b92) b8

theorem d11097 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 8 ∨ ¬ v 10 ∨ v 243 ∨ ¬ v 173 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d11098 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b15 : v 15 := u2x1 h.g9.c793 (neg2 b144)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b109 : ¬ v 109 := u2x0 h.g7.c654 (neg2 b99)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b8 : v 8 := u5x0 (d11095 v h) b207 (neg2 b92) (neg2 b99) b206
  have b100 : ¬ v 100 := u6x0 (d11097 v h) (neg2 b8) (neg2 b10) b243 (neg2 b173) b81
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b328 : ¬ v 328 := u3x0 h.g19.c1700 (neg2 b99) b3
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b600 : v 600 := u5x3 (d10486 v h) b3 (neg2 b275) b602 (neg2 b99)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b14 : v 14 := u3x2 h.g37.c3320 (neg2 b600) (neg2 b65)
  exact u4x4 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29) (neg2 b31)

theorem d11099 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 5 ∨ ¬ v 92 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b109 : ¬ v 109 := u2x0 h.g7.c654 (neg2 b99)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1700 (neg2 b99) b3
  have b334 : ¬ v 334 := u3x0 h.g19.c1745 (neg2 b99) b4
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b15 : v 15 := u5x0 (d11057 v h) (neg2 b10) (neg2 b6) b13 (neg2 b539)
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b413 : ¬ v 413 := u3x0 h.g24.c2183 (neg2 b275) b3
  have b600 : v 600 := u5x3 (d10486 v h) b3 (neg2 b275) b602 (neg2 b99)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  exact u2x2 h.g37.c3312 (neg2 b600) b66

theorem d11100 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 5 ∨ ¬ v 93 ∨ ¬ v 92 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b15 : v 15 := u5x0 (d11057 v h) (neg2 b10) (neg2 b6) b13 (neg2 b539)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b21 : ¬ v 21 := u4x2 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b22)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b35 : v 35 := u11x7 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b336 b288 b444
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  exact u4x4 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33) (neg2 b35)

theorem d11101 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 10 ∨ v 291 ∨ v 339 ∨ ¬ v 5 ∨ ¬ v 92 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b317 : ¬ v 317 := u6x2 (d10062 v h) b40 (neg2 b88) b318 b319 b321
  have b444 : v 444 := u11x10 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d11102 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 173 ∨ ¬ v 92 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b55 : v 55 := u4x1 (d11094 v h) (neg2 b2) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b99 : ¬ v 99 := u5x0 (d11099 v h) (neg2 b5) (neg2 b92) b13 (neg2 b539)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b10 : ¬ v 10 := u6x0 (d11100 v h) (neg2 b5) (neg2 b93) (neg2 b92) b13 (neg2 b539)
  have b15 : ¬ v 15 := u8x0 (d11101 v h) b10 b291 b339 (neg2 b5) (neg2 b92) b13 (neg2 b539)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b208 : ¬ v 208 := u3x0 h.g12.c1045 (neg2 b92) b8
  have b345 : ¬ v 345 := u3x0 h.g20.c1828 (neg2 b92) b8
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b475 : ¬ v 475 := u2x1 (d8420 v h) b25
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b341 : ¬ v 341 := u6x3 (d10084 v h) b90 b342 b343 b345 b346
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b53 : ¬ v 53 := u4x2 h.g6.c500 (neg2 b29) (neg2 b31) (neg2 b55)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b274 : v 274 := u6x5 (d9900 v h) b81 (neg2 b77) b273 b272 b53
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b56 : v 56 := u2x1 h.g14.c1277 (neg2 b274)
  have b32 : ¬ v 32 := u4x1 h.g6.c504 (neg2 b31) (neg2 b55) (neg2 b56)
  have b14 : ¬ v 14 := u4x0 h.g3.c308 (neg2 b16) (neg2 b55) (neg2 b56)
  have b476 : ¬ v 476 := u3x0 h.g28.c2433 (neg2 b66) b32
  have b413 : v 413 := u5x3 (d10420 v h) (neg2 b65) b14 b414 b411
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  exact u2x2 h.g28.c2434 (neg2 b477) b293

theorem d11103 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 173 ∨ ¬ v 92 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : ¬ v 5 := u5x0 (d11102 v h) (neg2 b173) (neg2 b92) b13 (neg2 b539)
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b3 : ¬ v 3 := u4x2 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b16)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b11 : ¬ v 11 := u4x0 h.g0.c27 (neg2 b15) (neg2 b12) (neg2 b16)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u5x5 (d10487 v h) (neg2 b275) b17 (neg2 b100) b604 b606

theorem d11104 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 606 ∨ v 321 ∨ ¬ v 15 ∨ ¬ v 100 ∨ ¬ v 61 ∨ v 113 ∨ ¬ v 6 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b40 : ¬ v 40 := u4x3 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b317 : ¬ v 317 := u6x2 (d10062 v h) b40 (neg2 b88) b318 b319 b321
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b604 : v 604 := u5x2 (d10255 v h) b317 (neg2 b100) b603 b606
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b19 : v 19 := u3x2 h.g38.c3357 (neg2 b604) (neg2 b61)
  exact u4x4 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19) (neg2 b22)

theorem d11105 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 10 ∨ v 606 ∨ v 5 ∨ ¬ v 93 ∨ ¬ v 6 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b243 : ¬ v 243 := u5x1 (d11086 v h) b5 (neg2 b22) b13 (neg2 b539)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b604 : v 604 := u5x3 (d10487 v h) (neg2 b275) b17 (neg2 b100) b606
  exact u3x3 h.g38.c3357 (neg2 b604) (neg2 b61) b19

theorem d11106 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 92 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b5 : ¬ v 5 := u5x0 (d11102 v h) (neg2 b173) (neg2 b92) b13 (neg2 b539)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b16 : ¬ v 16 := u5x0 (d11103 v h) (neg2 b173) (neg2 b92) b13 (neg2 b539)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b252 : ¬ v 252 := u10x0 (d11104 v h) b606 b321 (neg2 b15) (neg2 b100) (neg2 b61) b113 (neg2 b6) b13 (neg2 b539)
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b18 : ¬ v 18 := u8x0 (d11105 v h) (neg2 b10) b606 b5 (neg2 b93) (neg2 b6) b13 (neg2 b539)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b243 : ¬ v 243 := u5x1 (d11086 v h) b5 (neg2 b22) b13 (neg2 b539)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  exact u6x6 (d11097 v h) (neg2 b100) (neg2 b8) (neg2 b10) b243 (neg2 b173) b81

theorem d11107 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  exact u5x5 (d11088 v h) (neg2 b86) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)

theorem d11108 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 179 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b11 : v 11 := u7x1 (d11072 v h) (neg2 b100) b18 b4 (neg2 b137) b13 (neg2 b539)
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b24 : ¬ v 24 := u6x0 (d11011 v h) (neg2 b11) b114 (neg2 b539) b113 (neg2 b15)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b604 : ¬ v 604 := u3x0 h.g38.c3356 (neg2 b60) b18
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  exact u5x5 (d10255 v h) b317 (neg2 b100) b604 b603 b606

theorem d11109 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b114 : ¬ v 114 := u2x0 h.g7.c668 (neg2 b100)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b18 : v 18 := u4x0 (d11108 v h) (neg2 b179) b13 (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b603 : ¬ v 603 := u2x0 (d8424 v h) b17
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b243 : ¬ v 243 := u5x1 (d11086 v h) b5 (neg2 b22) b13 (neg2 b539)
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b604 : v 604 := u5x2 (d10255 v h) b317 (neg2 b100) b603 b606
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b19 : v 19 := u3x2 h.g38.c3357 (neg2 b604) (neg2 b61)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b36 : v 36 := u3x2 h.g39.c3440 (neg2 b612) (neg2 b62)
  exact u4x4 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d11110 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 11 ∨ v 606 ∨ ¬ v 18 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b444 : v 444 := u12x4 (d5727 v h) b19 b337 b289 b443 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  exact u5x5 (d10487 v h) (neg2 b275) b17 (neg2 b100) b604 b606

theorem d11111 (v : Nat → Prop) (h : Inputs v) : v 328 ∨ ¬ v 14 ∨ v 243 ∨ v 11 ∨ v 614 ∨ ¬ v 18 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b328 : ¬ v 328 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b55 : v 55 := u4x1 (d11094 v h) (neg2 b2) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b49 : ¬ v 49 := u4x2 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b55)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b450 : ¬ v 450 := u2x0 h.g26.c2333 b49
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b578 : v 578 := u9x2 (d11068 v h) b17 b19 b328 b11 (neg2 b93) b450 b13 (neg2 b539)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b364 : v 364 := u5x1 (d10105 v h) b90 (neg2 b359) b361 b360
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b104 : v 104 := u2x1 h.g22.c1970 (neg2 b364)
  have b39 : v 39 := u3x2 h.g22.c1975 (neg2 b364) (neg2 b102)
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b37 : ¬ v 37 := u4x0 h.g6.c556 (neg2 b39) (neg2 b53) (neg2 b55)
  have b612 : v 612 := u5x3 (d10274 v h) (neg2 b275) b33 b614 (neg2 b102)
  exact u3x3 h.g39.c3441 (neg2 b612) (neg2 b63) b37

theorem d11112 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 365 ∨ ¬ v 18 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b243 : ¬ v 243 := u5x0 (d11087 v h) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b100 : ¬ v 100 := u6x0 (d11110 v h) b11 b606 (neg2 b18) b13 (neg2 b539)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b328 : v 328 := u8x0 (d11111 v h) (neg2 b14) b243 b11 b614 (neg2 b18) b13 (neg2 b539)
  have b33 : v 33 := u3x2 h.g19.c1703 (neg2 b328) (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d11113 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 18 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b249 : ¬ v 249 := u2x0 h.g13.c1206 (neg2 b98)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b316 : ¬ v 316 := u3x0 h.g18.c1599 (neg2 b98) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1971 (neg2 b98) b13
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b311 : ¬ v 311 := u5x3 (d11032 v h) b13 (neg2 b84) b316 (neg2 b539)
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b61 : ¬ v 61 := u3x1 h.g35.c3060 (neg2 b576) b19
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d11114 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b98 : ¬ v 98 := u4x0 (d11113 v h) (neg2 b18) b13 (neg2 b539)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b365 : v 365 := u5x1 (d11112 v h) (neg2 b22) (neg2 b18) b13 (neg2 b539)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b56 : ¬ v 56 := u4x3 h.g5.c419 (neg2 b22) (neg2 b24) (neg2 b54)
  have b592 : v 592 := u4x3 (d10467 v h) b49 (neg2 b275) (neg2 b97)
  exact u3x3 h.g37.c3229 (neg2 b592) (neg2 b66) b56

theorem d11115 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 54 ∨ ¬ v 365 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b11 : ¬ v 11 := u4x1 h.g1.c156 (neg2 b5) (neg2 b51) (neg2 b54)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b55 : v 55 := u4x1 (d11094 v h) (neg2 b2) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b243 : ¬ v 243 := u5x0 (d11087 v h) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b23 : ¬ v 23 := u4x1 h.g5.c418 (neg2 b22) (neg2 b54) (neg2 b55)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b51) (neg2 b54)
  have b15 : v 15 := u14x0 (d11069 v h) b11 b333 b285 (neg2 b173) b243 (neg2 b51) (neg2 b22) b49 (neg2 b85) (neg2 b2) b168 b13 (neg2 b539)
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b375 : ¬ v 375 := u6x1 (d11017 v h) (neg2 b137) (neg2 b69) (neg2 b365) (neg2 b1) (neg2 b15)
  have b17 : ¬ v 17 := u4x2 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b24)
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b413 : v 413 := u7x1 (d11073 v h) b414 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2309 (neg2 b275) b17
  have b286 : v 286 := u7x3 (d10015 v h) b4 (neg2 b85) (neg2 b281) b283 b282 b285
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b104 : ¬ v 104 := u3x1 h.g15.c1377 (neg2 b286) b50
  have b340 : v 340 := u7x2 (d10081 v h) b6 (neg2 b85) b337 (neg2 b335) b339 b336
  exact u2x2 h.g20.c1788 (neg2 b340) b104

theorem d11116 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 134 ∨ v 114 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b11 : ¬ v 11 := u4x1 h.g1.c156 (neg2 b5) (neg2 b51) (neg2 b54)
  have b100 : ¬ v 100 := u7x0 (d11072 v h) b11 b18 b4 (neg2 b137) b13 (neg2 b539)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b22 : ¬ v 22 := u5x0 (d11115 v h) (neg2 b54) (neg2 b365) b13 (neg2 b539)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b443 : ¬ v 443 := u3x0 h.g26.c2296 (neg2 b380) b22
  have b17 : v 17 := u6x4 (d9788 v h) b58 (neg2 b73) b114 b113 b112
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d11117 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 114 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b443 : ¬ v 443 := u3x0 h.g26.c2296 (neg2 b380) b22
  have b17 : v 17 := u6x4 (d9788 v h) b58 (neg2 b73) b114 b113 b112
  have b149 : v 149 := u6x2 (d9812 v h) b78 (neg2 b73) b147 b148 b18
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b99 : v 99 := u2x1 h.g9.c805 (neg2 b149)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b184 : ¬ v 184 := u2x0 h.g11.c944 (neg2 b99)
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b444 : v 444 := u12x10 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11118 (v : Nat → Prop) (h : Inputs v) : v 340 ∨ v 443 ∨ v 444 ∨ v 19 ∨ v 11 ∨ ¬ v 102 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b340 : ¬ v 340 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b335 : ¬ v 335 := u6x3 (d10077 v h) b90 b340 b337 b339 b336
  have b292 : v 292 := u12x7 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b340 (neg2 b93) (neg2 b85) b6
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b35 : v 35 := u3x2 h.g16.c1421 (neg2 b292) (neg2 b102)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b414 : v 414 := u7x0 (d11073 v h) b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d11119 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 11 ∨ ¬ v 102 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u7x7 (d11073 v h) b414 b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)

theorem d11120 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 592 ∨ v 620 ∨ v 544 ∨ v 543 ∨ v 50 ∨ v 619 ∨ v 4 ∨ ¬ v 85 ∨ v 354 ∨ v 591 ∨ v 355 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inl z))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b97 : ¬ v 97 := u5x2 (d10234 v h) (neg2 b281) b50 b592 b591
  have b104 : ¬ v 104 := u5x2 (d10291 v h) (neg2 b281) b50 b620 b619
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  exact u5x5 (d10098 v h) b97 b354 b355 (neg2 b353) b358

theorem d11121 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 22 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b243 : ¬ v 243 := u5x0 (d11087 v h) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b55 : v 55 := u4x1 (d11094 v h) (neg2 b2) b13 (neg2 b539)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b354 : ¬ v 354 := u2x0 h.g21.c1893 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b591 : ¬ v 591 := u2x0 h.g36.c3206 b381
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b100 : ¬ v 100 := u7x0 (d11072 v h) b11 b18 b4 (neg2 b137) b13 (neg2 b539)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b49 : ¬ v 49 := u4x2 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b55)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b34 : v 34 := u5x0 (d11119 v h) b11 (neg2 b102) b13 (neg2 b539)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b443 : v 443 := u8x1 (d11118 v h) b340 b444 b19 b11 (neg2 b102) b13 (neg2 b539)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b376 : ¬ v 376 := u3x1 h.g26.c2293 (neg2 b443) b18
  have b50 : ¬ v 50 := u4x2 h.g6.c544 (neg2 b34) (neg2 b39) (neg2 b55)
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b620 : ¬ v 620 := u3x0 h.g39.c3521 (neg2 b60) b50
  have b592 : ¬ v 592 := u3x0 h.g36.c3224 (neg2 b60) b50
  have b281 : ¬ v 281 := u12x0 (d11120 v h) b592 b620 b544 b543 b50 b619 b4 (neg2 b85) b354 b591 b355
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u7x0 (d11073 v h) b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b334 : v 334 := u7x2 (d10071 v h) b4 (neg2 b85) b331 (neg2 b329) b333 b330
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b104 : v 104 := u2x1 h.g19.c1743 (neg2 b334)
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b24 : v 24 := u6x0 (d10205 v h) (neg2 b317) b576 b578 b575 (neg2 b93)
  have b16 : v 16 := u6x1 (d10138 v h) (neg2 b317) b546 b544 b543 (neg2 b85)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d11122 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 34 ∨ v 413 ∨ ¬ v 22 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u4x0 (d11121 v h) (neg2 b22) b13 (neg2 b539)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b324 : ¬ v 324 := u2x0 h.g19.c1668 (neg2 b65)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b243 : ¬ v 243 := u5x0 (d11087 v h) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b414 : v 414 := u7x0 (d11073 v h) b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  exact u3x3 h.g26.c2309 (neg2 b445) (neg2 b275) b17

theorem d11123 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 413 ∨ v 614 ∨ ¬ v 22 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b243 : ¬ v 243 := u5x0 (d11087 v h) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b55 : v 55 := u4x1 (d11094 v h) (neg2 b2) b13 (neg2 b539)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b50 : ¬ v 50 := u4x2 h.g6.c544 (neg2 b34) (neg2 b39) (neg2 b55)
  have b444 : v 444 := u6x0 (d11122 v h) (neg2 b34) b413 (neg2 b22) b13 (neg2 b539)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b54 : ¬ v 54 := u4x2 h.g5.c418 (neg2 b22) (neg2 b23) (neg2 b55)
  have b38 : ¬ v 38 := u4x2 h.g4.c362 (neg2 b22) (neg2 b23) (neg2 b39)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b305 : ¬ v 305 := u5x1 (d10272 v h) b38 b614 b612 (neg2 b102)
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b169 : v 169 := u6x3 (d9828 v h) b78 (neg2 b77) b168 b167 b50
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b56 : v 56 := u2x1 h.g10.c863 (neg2 b169)
  have b509 : v 509 := u5x2 (d10120 v h) b38 (neg2 b353) b508 b507
  have b40 : ¬ v 40 := u4x1 h.g6.c560 (neg2 b39) (neg2 b55) (neg2 b56)
  exact u3x3 h.g29.c2567 (neg2 b509) (neg2 b317) b40

theorem d11124 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 22 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u4x0 (d11121 v h) (neg2 b22) b13 (neg2 b539)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b243 : ¬ v 243 := u5x0 (d11087 v h) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b330 : ¬ v 330 := u2x0 h.g19.c1713 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b11 : v 11 := u5x1 (d11119 v h) b34 (neg2 b102) b13 (neg2 b539)
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b329 : ¬ v 329 := u6x3 (d10070 v h) b90 b334 b331 b333 b330
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b35 : ¬ v 35 := u4x2 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b38)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b444 : v 444 := u12x10 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b443 b336 b288 b6
  exact u3x3 h.g26.c2302 (neg2 b444) (neg2 b60) b18

theorem d11125 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 22 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b55 : v 55 := u4x1 (d11094 v h) (neg2 b2) b13 (neg2 b539)
  have b34 : v 34 := u4x0 (d11124 v h) (neg2 b22) b13 (neg2 b539)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u5x0 (d11087 v h) (neg2 b22) (neg2 b137) b13 (neg2 b539)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b50 : ¬ v 50 := u4x2 h.g6.c544 (neg2 b34) (neg2 b39) (neg2 b55)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b17 : ¬ v 17 := u4x0 (d11121 v h) (neg2 b22) b13 (neg2 b539)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b336 : ¬ v 336 := u2x0 h.g20.c1758 (neg2 b65)
  have b288 : ¬ v 288 := u2x0 h.g16.c1386 (neg2 b65)
  have b282 : ¬ v 282 := u2x0 h.g15.c1341 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b286 : v 286 := u7x3 (d10015 v h) b4 (neg2 b85) (neg2 b281) b283 b282 b285
  have b99 : ¬ v 99 := u3x1 h.g15.c1373 (neg2 b286) b4
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b23 : ¬ v 23 := u4x1 h.g5.c418 (neg2 b22) (neg2 b54) (neg2 b55)
  have b444 : ¬ v 444 := u3x0 h.g26.c2306 (neg2 b65) b23
  have b19 : v 19 := u12x0 (d5727 v h) b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b51 : ¬ v 51 := u4x2 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b54)
  have b339 : v 339 := u7x5 (d10081 v h) b6 (neg2 b85) b340 b337 (neg2 b335) b336
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  exact u2x2 h.g20.c1781 (neg2 b339) b97

theorem d11126 (v : Nat → Prop) (h : Inputs v) : v 114 ∨ v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b114 : ¬ v 114 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b55 : v 55 := u4x1 (d11094 v h) (neg2 b2) b13 (neg2 b539)
  have b90 : ¬ v 90 := u3x0 (d11056 v h) b13 (neg2 b539)
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b22 : v 22 := u4x0 (d11117 v h) b114 b13 (neg2 b539)
  have b34 : v 34 := u4x0 (d11124 v h) (neg2 b22) b13 (neg2 b539)
  have b281 : ¬ v 281 := u4x0 (d11125 v h) (neg2 b22) b13 (neg2 b539)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b614 : v 614 := u6x2 (d11123 v h) (neg2 b34) b413 (neg2 b22) b13 (neg2 b539)
  have b444 : v 444 := u6x0 (d11122 v h) (neg2 b34) b413 (neg2 b22) b13 (neg2 b539)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b134 : v 134 := u5x1 (d11116 v h) (neg2 b365) b114 b13 (neg2 b539)
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  have b56 : v 56 := u2x1 h.g8.c725 (neg2 b134)
  exact u4x4 h.g5.c420 (neg2 b23) (neg2 b24) (neg2 b55) (neg2 b56)

theorem d11127 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b381 : ¬ v 381 := u3x1 h.g31.c2675 (neg2 b539) b13
  have b360 : ¬ v 360 := u3x0 h.g22.c1941 (neg2 b57) b13
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b575 : ¬ v 575 := u2x0 h.g34.c3041 b381
  have b69 : v 69 := u4x2 (d10399 v h) (neg2 b65) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b2 : v 2 := u3x0 (d11098 v h) b13 (neg2 b539)
  have b173 : v 173 := u3x0 (d11107 v h) b13 (neg2 b539)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b92 : ¬ v 92 := u4x1 (d11106 v h) (neg2 b173) b13 (neg2 b539)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10385 v h) (neg2 b65) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : v 5 := u3x0 (d11109 v h) b13 (neg2 b539)
  have b18 : ¬ v 18 := u3x0 (d11114 v h) b13 (neg2 b539)
  have b114 : v 114 := u3x0 (d11126 v h) b13 (neg2 b539)
  have b98 : v 98 := u2x1 h.g7.c667 (neg2 b114)
  have b249 : ¬ v 249 := u2x0 h.g13.c1206 (neg2 b98)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b316 : ¬ v 316 := u3x0 h.g18.c1599 (neg2 b98) b13
  have b364 : ¬ v 364 := u3x0 h.g22.c1971 (neg2 b98) b13
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b311 : ¬ v 311 := u5x3 (d11032 v h) b13 (neg2 b84) b316 (neg2 b539)
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b34 : v 34 := u4x0 (d11124 v h) (neg2 b22) b13 (neg2 b539)
  have b281 : ¬ v 281 := u4x0 (d11125 v h) (neg2 b22) b13 (neg2 b539)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b444 : v 444 := u6x0 (d11122 v h) (neg2 b34) b413 (neg2 b22) b13 (neg2 b539)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d11128 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 596 ∨ v 373 ∨ v 11 ∨ v 15 ∨ ¬ v 98 ∨ ¬ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b595 : ¬ v 595 := u3x0 h.g37.c3269 (neg2 b380) b11
  have b374 : ¬ v 374 := u3x0 h.g23.c2061 (neg2 b305) b11
  have b598 : v 598 := u6x5 (d10240 v h) b11 (neg2 b305) (neg2 b98) b595 b596
  have b375 : v 375 := u5x3 (d10303 v h) b11 (neg2 b380) b374 b373
  have b365 : v 365 := u2x1 h.g37.c3288 (neg2 b598)
  exact u3x3 h.g23.c2071 (neg2 b375) (neg2 b365) b15

theorem d11134 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 16 ∨ v 15 ∨ v 373 ∨ v 11 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 138 ∨ v 592 ∨ ¬ v 61 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b369 : v 369 := u6x5 (d10115 v h) b15 (neg2 b84) (neg2 b365) b367 b366
  have b375 : ¬ v 375 := u3x0 h.g23.c2071 (neg2 b365) b15
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b374 : v 374 := u5x2 (d10303 v h) b11 (neg2 b380) b375 b373
  have b273 : ¬ v 273 := u2x0 h.g14.c1273 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b50 : v 50 := u3x2 h.g9.c773 (neg2 b138) (neg2 b97)
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b56 : ¬ v 56 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b50)
  have b49 : v 49 := u4x0 (d10467 v h) (neg2 b275) (neg2 b97) b592
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  have b272 : ¬ v 272 := u2x0 h.g14.c1271 b54
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u6x6 (d9900 v h) b81 (neg2 b77) b273 b272 b53 b274

theorem d11136 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 381 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b14 : v 14 := u3x2 h.g24.c2171 (neg2 b411) (neg2 b381)
  exact u4x4 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3) (neg2 b14)

theorem d11137 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 102 ∨ v 575 ∨ v 576 ∨ ¬ v 93 ∨ ¬ v 61 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b33 : v 33 := u3x2 h.g7.c626 (neg2 b69) (neg2 b88)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u11x11 (d6337 v h) (neg2 b88) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575

theorem d11139 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 12 ∨ ¬ v 92 ∨ ¬ v 93 ∨ ¬ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  exact u4x4 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d11145 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 69 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  exact u3x3 h.g10.c899 (neg2 b172) (neg2 b84) b5

theorem d11147 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 69 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10326 v h) (neg2 b69) b173
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  exact u5x5 (d11088 v h) (neg2 b86) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)

theorem d11148 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 137 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b373 : ¬ v 373 := u3x0 h.g23.c2055 (neg2 b66) b15
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b414 : v 414 := u7x0 (d11073 v h) b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b334 : v 334 := u7x2 (d10071 v h) b4 (neg2 b85) b331 (neg2 b329) b333 b330
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b26 : v 26 := u3x2 h.g19.c1747 (neg2 b334) (neg2 b101)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b316 : v 316 := u6x2 (d10051 v h) b14 (neg2 b85) b312 b313 (neg2 b311)
  exact u3x3 h.g18.c1602 (neg2 b316) (neg2 b101) b31

theorem d11149 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 137 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u3x0 (d11145 v h) (neg2 b69) (neg2 b539)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b20 : ¬ v 20 := u7x0 (d11148 v h) (neg2 b7) (neg2 b137) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b39 : ¬ v 39 := u4x3 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d11150 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 208 ∨ ¬ v 20 ∨ ¬ v 444 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b316 : v 316 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b207 : ¬ v 207 := u3x0 (d11145 v h) (neg2 b69) (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b31 : v 31 := u3x2 h.g18.c1602 (neg2 b316) (neg2 b101)
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b9 : ¬ v 9 := u4x0 h.g0.c80 (neg2 b13) (neg2 b29) (neg2 b31)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b44) (neg2 b45)
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  exact u2x2 h.g29.c2527 b379 b63

theorem d11151 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 2 ∨ ¬ v 444 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b376 : ¬ v 376 := u3x1 h.g34.c3050 (neg2 b575) b18
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  exact u2x2 h.g24.c2149 b376 b60

theorem d11152 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 137 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u6x0 (d11149 v h) (neg2 b137) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b11 : v 11 := u7x2 (d11073 v h) b414 b413 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b18 : ¬ v 18 := u4x2 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b22)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b411 : ¬ v 411 := u3x0 h.g24.c2170 (neg2 b380) b12
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d11153 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 578 ∨ v 575 ∨ ¬ v 20 ∨ v 192 ∨ ¬ v 85 ∨ ¬ v 444 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inl z))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u3x0 (d11145 v h) (neg2 b69) (neg2 b539)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b316 : ¬ v 316 := u5x0 (d11150 v h) b208 (neg2 b20) (neg2 b444) (neg2 b539)
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d11154 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 582 ∨ v 578 ∨ v 575 ∨ ¬ v 20 ∨ ¬ v 62 ∨ ¬ v 93 ∨ ¬ v 61 ∨ ¬ v 22 ∨ ¬ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b576 : v 576 := u5x1 (d10199 v h) b311 b578 b575 (neg2 b93)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b579 : ¬ v 579 := u3x0 h.g35.c3095 (neg2 b380) b30
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d11155 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 311 ∨ v 546 ∨ v 4 ∨ v 14 ∨ ¬ v 2 ∨ ¬ v 85 ∨ ¬ v 444 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b18 : ¬ v 18 := u4x2 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b23)
  have b543 : v 543 := u6x4 (d10137 v h) b14 (neg2 b311) b546 b544 (neg2 b85)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : ¬ v 376 := u3x1 h.g31.c2712 (neg2 b543) b4
  exact u2x2 h.g24.c2149 b376 b60

theorem d11157 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 6 ∨ v 199 ∨ v 197 ∨ ¬ v 3 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d11158 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b7 : ¬ v 7 := u6x0 (d11149 v h) (neg2 b137) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b575 : ¬ v 575 := u4x0 (d11151 v h) (neg2 b2) (neg2 b444) (neg2 b1)
  have b414 : v 414 := u6x0 (d11152 v h) (neg2 b137) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b359 : ¬ v 359 := u3x1 h.g25.c2196 (neg2 b414) b14
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b208 : v 208 := u8x0 (d11153 v h) b578 b575 (neg2 b20) b192 (neg2 b85) (neg2 b444) (neg2 b539)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b311 : v 311 := u12x0 (d11154 v h) (neg2 b27) (neg2 b94) b582 b578 b575 (neg2 b20) (neg2 b62) (neg2 b93) (neg2 b61) (neg2 b22) (neg2 b380)
  have b437 : ¬ v 437 := u2x0 h.g25.c2258 (neg2 b311)
  have b316 : v 316 := u6x2 (d10051 v h) b14 (neg2 b85) b312 b313 (neg2 b311)
  have b103 : v 103 := u2x1 h.g18.c1598 (neg2 b316)
  have b129 : ¬ v 129 := u2x0 h.g8.c710 (neg2 b103)
  have b199 : ¬ v 199 := u2x0 h.g11.c986 (neg2 b103)
  have b234 : ¬ v 234 := u2x0 h.g13.c1124 (neg2 b103)
  have b65 : ¬ v 65 := u9x0 (d11155 v h) (neg2 b311) b546 b4 b14 (neg2 b2) (neg2 b85) (neg2 b444) (neg2 b13)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b543 : ¬ v 543 := u3x0 h.g31.c2716 (neg2 b381) b14
  have b544 : v 544 := u6x3 (d10137 v h) b14 (neg2 b311) b546 b543 (neg2 b85)
  have b6 : v 6 := u3x2 h.g31.c2722 (neg2 b544) (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g31.c2721 (neg2 b544) b4
  have b8 : v 8 := u3x2 h.g31.c2723 (neg2 b544) (neg2 b62)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b438 : v 438 := u5x2 (d9920 v h) b60 (neg2 b381) b14 b437
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b275 : ¬ v 275 := u5x1 (d10483 v h) b25 b582 (neg2 b94) b580
  have b55 : v 55 := u2x1 h.g25.c2262 (neg2 b438)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b232 : ¬ v 232 := u2x0 h.g13.c1117 b87
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b41 : ¬ v 41 := u6x0 (d11157 v h) (neg2 b6) b199 b197 (neg2 b3) (neg2 b539)
  have b127 : v 127 := u6x2 (d9800 v h) b58 (neg2 b76) b128 b129 b41
  have b328 : ¬ v 328 := u3x0 h.g19.c1704 (neg2 b103) b41
  have b46 : v 46 := u2x1 h.g8.c705 (neg2 b127)
  have b323 : ¬ v 323 := u6x5 (d10063 v h) b90 b328 b325 b324 b327
  have b44 : ¬ v 44 := u4x2 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b46)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b233 : v 233 := u6x2 (d9872 v h) b80 (neg2 b76) b234 b44 b232
  have b11 : v 11 := u5x2 (d9722 v h) b59 (neg2 b380) b401 b402
  have b47 : v 47 := u2x1 h.g13.c1122 (neg2 b233)
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d11159 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 14 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b65 : ¬ v 65 := u3x1 h.g31.c2725 (neg2 b544) b14
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b12 : v 12 := u5x1 (d10419 v h) (neg2 b64) b414 b413 b411
  have b4 : v 4 := u3x2 h.g31.c2721 (neg2 b544) (neg2 b60)
  exact u4x4 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d11162 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 311 ∨ v 310 ∨ v 543 ∨ v 572 ∨ v 544 ∨ ¬ v 85 ∨ ¬ v 92 ∨ v 306 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b571 : ¬ v 571 := u3x0 h.g34.c3013 (neg2 b380) b12
  have b305 : ¬ v 305 := u6x3 (d10047 v h) b12 (neg2 b92) b310 b307 b306
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  have b546 : v 546 := u5x1 (d10135 v h) b305 b544 b543 (neg2 b85)
  have b353 : ¬ v 353 := u3x1 h.g34.c3038 (neg2 b574) b12
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d11163 (v : Nat → Prop) (h : Inputs v) : v 103 ∨ v 65 ∨ v 544 ∨ ¬ v 85 ∨ ¬ v 92 ∨ ¬ v 444 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : ¬ v 103 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b543 : ¬ v 543 := u3x0 h.g31.c2716 (neg2 b381) b14
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b12 : v 12 := u10x0 (d11162 v h) b311 b310 b543 b572 b544 (neg2 b85) (neg2 b92) b306 (neg2 b539)
  have b17 : ¬ v 17 := u4x2 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c5 (neg2 b1) (neg2 b3) (neg2 b12)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b401 : v 401 := u5x3 (d9722 v h) b59 (neg2 b380) b11 b402
  exact u2x2 h.g24.c2121 (neg2 b401) (neg2 b305)

theorem d11164 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 103 ∨ ¬ v 60 ∨ v 592 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 138 ∨ ¬ v 444 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b129 : ¬ v 129 := u2x0 h.g8.c710 (neg2 b103)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b615 : ¬ v 615 := u2x0 (d8442 v h) b41
  have b127 : v 127 := u6x2 (d9800 v h) b58 (neg2 b76) b128 b129 b41
  have b46 : v 46 := u2x1 h.g8.c705 (neg2 b127)
  have b42 : ¬ v 42 := u4x2 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b46)
  have b21 : ¬ v 21 := u4x0 h.g4.c387 (neg2 b22) (neg2 b45) (neg2 b46)
  have b616 : ¬ v 616 := u3x0 h.g39.c3479 (neg2 b60) b42
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b365 : v 365 := u4x0 (d10279 v h) (neg2 b103) b615 b616
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b9 : v 9 := u3x2 h.g30.c2674 (neg2 b539) (neg2 b379)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b11 : ¬ v 11 := u4x1 h.g1.c135 (neg2 b9) (neg2 b45) (neg2 b46)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  exact u13x13 (d11134 v h) (neg2 b365) (neg2 b16) b15 b373 b11 (neg2 b9) (neg2 b6) (neg2 b18) (neg2 b138) b592 (neg2 b61) (neg2 b22) (neg2 b539)

theorem d11165 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ ¬ v 85 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b544 : ¬ v 544 := u6x0 (d11159 v h) b14 (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b103 : v 103 := u8x0 (d11163 v h) b65 b544 (neg2 b85) (neg2 b92) (neg2 b444) (neg2 b22) (neg2 b539)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b41 : v 41 := u11x0 (d11164 v h) (neg2 b103) (neg2 b60) b592 (neg2 b85) (neg2 b6) (neg2 b18) (neg2 b138) (neg2 b444) (neg2 b22) (neg2 b539)
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b41) (neg2 b45)
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  exact u2x2 h.g29.c2527 b379 b63

theorem d11166 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b65 : v 65 := u6x0 (d11165 v h) (neg2 b85) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b411 : v 411 := u5x4 (d10420 v h) (neg2 b65) b14 b414 b413
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  exact u3x3 h.g30.c2671 (neg2 b539) (neg2 b376) b2

theorem d11167 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  have b17 : ¬ v 17 := u4x2 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b23)
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b376 : ¬ v 376 := u3x1 h.g30.c2671 (neg2 b539) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b14 : v 14 := u5x1 (d10420 v h) (neg2 b65) b414 b413 b411
  have b3 : ¬ v 3 := u4x2 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b14)
  have b19 : ¬ v 19 := u4x2 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b23)
  have b12 : ¬ v 12 := u4x0 h.g2.c194 (neg2 b14) (neg2 b22) (neg2 b23)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b88 : ¬ v 88 := u7x0 (d11137 v h) (neg2 b102) b575 b576 (neg2 b93) (neg2 b61) (neg2 b539)
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b16 : v 16 := u2x1 h.g7.c655 (neg2 b109)
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b24 : ¬ v 24 := u4x3 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b23)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : ¬ v 21 := u4x2 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b23)
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d11169 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 164 ∨ ¬ v 9 ∨ v 128 ∨ v 162 ∨ v 243 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b129 : ¬ v 129 := u2x0 h.g8.c710 (neg2 b103)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  have b127 : v 127 := u6x2 (d9800 v h) b58 (neg2 b76) b128 b129 b41
  have b163 : ¬ v 163 := u2x0 h.g9.c846 b47
  have b46 : v 46 := u2x1 h.g8.c705 (neg2 b127)
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  exact u4x4 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b42) (neg2 b46)

theorem d11170 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 21 ∨ v 316 ∨ v 304 ∨ v 63 ∨ v 303 ∨ v 576 ∨ ¬ v 381 ∨ ¬ v 69 ∨ v 300 ∨ v 312 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b299 : ¬ v 299 := u6x1 (d10035 v h) b89 b301 b300 b303 b304
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b347 : ¬ v 347 := u3x1 h.g35.c3078 (neg2 b578) b21
  have b534 : ¬ v 534 := u2x0 h.g30.c2639 (neg2 b359)
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b39 : v 39 := u5x2 (d9992 v h) b63 (neg2 b381) b534 b533
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d11171 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 316 ∨ v 304 ∨ v 164 ∨ v 63 ∨ v 303 ∨ ¬ v 9 ∨ v 576 ∨ ¬ v 381 ∨ v 162 ∨ ¬ v 102 ∨ ¬ v 18 ∨ ¬ v 61 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b88 : ¬ v 88 := u7x0 (d11137 v h) (neg2 b102) b575 b576 (neg2 b93) (neg2 b61) (neg2 b539)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b41 : v 41 := u12x0 (d11170 v h) b21 b316 b304 b63 b303 b576 (neg2 b381) (neg2 b69) b300 b312 (neg2 b539)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b163 : ¬ v 163 := u2x0 h.g9.c846 b47
  have b268 : ¬ v 268 := u2x0 h.g14.c1260 b47
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  have b48 : v 48 := u2x1 h.g14.c1263 (neg2 b269)
  exact u4x4 h.g4.c377 (neg2 b18) (neg2 b24) (neg2 b42) (neg2 b48)

theorem d11173 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 3 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b65 : ¬ v 65 := u5x0 (d11167 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  exact u2x2 h.g7.c649 (neg2 b107) b12

theorem d11174 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 21 ∨ v 3 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : v 9 := u6x0 (d11173 v h) b3 (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b65 : ¬ v 65 := u5x0 (d11167 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b66 : ¬ v 66 := u7x6 (d10588 v h) (neg2 b444) (neg2 b10) b411 b413 (neg2 b138) (neg2 b21)
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b15 : v 15 := u3x2 h.g31.c2676 (neg2 b539) (neg2 b382)
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  exact u2x2 h.g7.c655 (neg2 b109) b16

theorem d11176 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 578 ∨ v 89 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 444 ∨ v 319 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : ¬ v 365 := u3x1 h.g35.c3080 (neg2 b578) b24
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d11177 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 316 ∨ v 280 ∨ v 17 ∨ v 11 ∨ v 373 ∨ v 279 ∨ v 576 ∨ ¬ v 93 ∨ v 276 ∨ v 312 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b275 : ¬ v 275 := u6x5 (d10007 v h) b89 b280 b277 b276 b279
  have b311 : ¬ v 311 := u5x4 (d10049 v h) b89 b316 b312 b313
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b375 : v 375 := u5x3 (d10303 v h) b11 (neg2 b380) b374 b373
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d11178 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 3 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : v 9 := u6x0 (d11173 v h) b3 (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b65 : ¬ v 65 := u5x0 (d11167 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b85 : ¬ v 85 := u5x0 (d11166 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b17 : ¬ v 17 := u4x2 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b21)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b88 : ¬ v 88 := u7x0 (d11137 v h) (neg2 b102) b575 b576 (neg2 b93) (neg2 b61) (neg2 b539)
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b10 : ¬ v 10 := u7x0 (d11174 v h) (neg2 b21) b3 (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b103 : ¬ v 103 := u9x0 (d11169 v h) b164 (neg2 b9) b128 b162 b243 (neg2 b18) (neg2 b22) (neg2 b539)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b89 : v 89 := u12x0 (d11177 v h) b316 b280 b17 b11 b373 b279 b576 (neg2 b93) b276 b312 (neg2 b539)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b163 : ¬ v 163 := u2x0 h.g9.c846 b47
  have b268 : ¬ v 268 := u2x0 h.g14.c1260 b47
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  have b42 : v 42 := u6x4 (d9824 v h) b78 (neg2 b76) b163 b162 b164
  have b48 : v 48 := u2x1 h.g14.c1263 (neg2 b269)
  have b15 : ¬ v 15 := u4x1 h.g1.c119 (neg2 b1) (neg2 b41) (neg2 b48)
  have b24 : ¬ v 24 := u4x1 h.g4.c377 (neg2 b18) (neg2 b42) (neg2 b48)
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  exact u2x2 h.g37.c3247 b382 b66

theorem d11179 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 267 ∨ v 199 ∨ ¬ v 9 ∨ v 411 ∨ v 414 ∨ ¬ v 6 ∨ ¬ v 69 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b197 : ¬ v 197 := u2x0 h.g11.c980 (neg2 b89)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b198 : ¬ v 198 := u2x0 h.g11.c984 b47
  have b268 : ¬ v 268 := u2x0 h.g14.c1260 b47
  have b269 : v 269 := u6x5 (d9896 v h) b81 (neg2 b76) b268 b267 b45
  have b43 : v 43 := u6x5 (d9848 v h) b79 (neg2 b76) b198 b199 b197
  have b48 : v 48 := u2x1 h.g14.c1263 (neg2 b269)
  have b15 : ¬ v 15 := u4x1 h.g1.c119 (neg2 b1) (neg2 b41) (neg2 b48)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b43) (neg2 b48)
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  exact u2x2 h.g37.c3247 b382 b66

theorem d11181 (v : Nat → Prop) (h : Inputs v) : v 103 ∨ v 164 ∨ v 63 ∨ v 21 ∨ ¬ v 9 ∨ v 576 ∨ ¬ v 381 ∨ v 162 ∨ ¬ v 102 ∨ ¬ v 18 ∨ ¬ v 61 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : ¬ v 103 := fun z => rejected (Or.inl z)
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  exact u14x14 (d11171 v h) b21 b316 b304 b164 b63 b303 (neg2 b9) b576 (neg2 b381) b162 (neg2 b102) (neg2 b18) (neg2 b61) (neg2 b539)

theorem d11182 (v : Nat → Prop) (h : Inputs v) : v 164 ∨ v 63 ∨ v 21 ∨ ¬ v 9 ∨ v 576 ∨ ¬ v 381 ∨ v 162 ∨ v 243 ∨ ¬ v 18 ∨ ¬ v 61 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b164 : ¬ v 164 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b103 : v 103 := u12x0 (d11181 v h) b164 b63 b21 (neg2 b9) b576 (neg2 b381) b162 (neg2 b102) (neg2 b18) (neg2 b61) (neg2 b539)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b128 : v 128 := u9x3 (d11169 v h) (neg2 b103) b164 (neg2 b9) b162 b243 (neg2 b18) (neg2 b22) (neg2 b539)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  exact u2x2 h.g8.c708 (neg2 b128) b47

theorem d11183 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b65 : ¬ v 65 := u5x0 (d11167 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b85 : ¬ v 85 := u5x0 (d11166 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b9 : v 9 := u6x0 (d11173 v h) b3 (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b21 : ¬ v 21 := u6x0 (d11178 v h) b3 (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b88 : ¬ v 88 := u7x0 (d11137 v h) (neg2 b102) b575 b576 (neg2 b93) (neg2 b61) (neg2 b539)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b89 : ¬ v 89 := u10x0 (d11179 v h) b267 b199 (neg2 b9) b411 b414 (neg2 b6) (neg2 b69) b413 (neg2 b539)
  have b164 : v 164 := u12x0 (d11182 v h) b63 b21 (neg2 b9) b576 (neg2 b381) b162 b243 (neg2 b18) (neg2 b61) (neg2 b22) (neg2 b539)
  have b103 : ¬ v 103 := u2x1 h.g9.c848 (neg2 b164)
  have b99 : v 99 := u2x1 h.g9.c847 (neg2 b164)
  have b48 : v 48 := u2x1 h.g9.c849 (neg2 b164)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b109 : ¬ v 109 := u2x0 h.g7.c654 (neg2 b99)
  have b10 : v 10 := u5x1 (d10005 v h) (neg2 b99) b243 b242 b241
  have b41 : v 41 := u12x0 (d11170 v h) b21 b316 b304 b63 b303 b576 (neg2 b381) (neg2 b69) b300 b312 (neg2 b539)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b17 : ¬ v 17 := u4x0 h.g4.c371 (neg2 b24) (neg2 b41) (neg2 b48)
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b11 : v 11 := u12x4 (d11177 v h) b89 b316 b280 b17 b373 b279 b576 (neg2 b93) b276 b312 (neg2 b539)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d11184 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b3 : v 3 := u5x0 (d11183 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b65 : ¬ v 65 := u5x0 (d11167 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b85 : ¬ v 85 := u5x0 (d11166 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b276 : ¬ v 276 := u2x0 h.g14.c1292 (neg2 b61)
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b21 : v 21 := u12x2 (d11182 v h) b164 b63 (neg2 b9) b576 (neg2 b381) b162 b243 (neg2 b18) (neg2 b61) (neg2 b22) (neg2 b539)
  have b103 : ¬ v 103 := u9x0 (d11169 v h) b164 (neg2 b9) b128 b162 b243 (neg2 b18) (neg2 b22) (neg2 b539)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b17 : ¬ v 17 := u4x2 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b21)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b88 : ¬ v 88 := u7x0 (d11137 v h) (neg2 b102) b575 b576 (neg2 b93) (neg2 b61) (neg2 b539)
  have b89 : v 89 := u12x0 (d11177 v h) b316 b280 b17 b11 b373 b279 b576 (neg2 b93) b276 b312 (neg2 b539)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b199 : v 199 := u10x2 (d11179 v h) (neg2 b89) b267 (neg2 b9) b411 b414 (neg2 b6) (neg2 b69) b413 (neg2 b539)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b48 : v 48 := u2x1 h.g11.c987 (neg2 b199)
  exact u4x4 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41) (neg2 b48)

theorem d11185 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : ¬ v 137 := u5x0 (d11158 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b65 : ¬ v 65 := u5x0 (d11167 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b3 : v 3 := u5x0 (d11183 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b9 : ¬ v 9 := u5x0 (d11184 v h) (neg2 b444) (neg2 b22) b413 (neg2 b539)
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b66 : ¬ v 66 := u7x6 (d10588 v h) (neg2 b444) (neg2 b10) b411 b413 (neg2 b138) (neg2 b21)
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b15 : v 15 := u3x2 h.g31.c2676 (neg2 b539) (neg2 b382)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  exact u2x2 h.g27.c2401 b378 b62

theorem d11186 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 576 ∨ ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 61 ∨ ¬ v 3 ∨ ¬ v 69 ∨ v 444 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u3x0 (d11145 v h) (neg2 b69) (neg2 b539)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b293 : ¬ v 293 := u8x0 (d5958 v h) b576 b20 (neg2 b93) b444 b443 b575 b19
  have b341 : ¬ v 341 := u8x0 (d5982 v h) b20 (neg2 b93) b576 b444 b443 b575 b19
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b27 : v 27 := u5x3 (d9959 v h) (neg2 b61) b378 b490 b489
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d11187 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 21 ∨ v 411 ∨ ¬ v 61 ∨ ¬ v 3 ∨ ¬ v 63 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b444 : ¬ v 444 := u4x0 (d11185 v h) (neg2 b22) b413 (neg2 b539)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b10 : v 10 := u5x1 (d10426 v h) (neg2 b63) b414 b413 b411
  have b6 : v 6 := u5x1 (d10427 v h) (neg2 b61) b414 b413 b411
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b8 : ¬ v 8 := u10x0 (d11186 v h) b576 (neg2 b6) (neg2 b10) (neg2 b21) (neg2 b61) (neg2 b3) (neg2 b69) b444 (neg2 b539)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21)
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b608 : v 608 := u5x2 (d10263 v h) b317 b610 (neg2 b101) b607
  have b29 : v 29 := u3x2 h.g38.c3400 (neg2 b608) (neg2 b63)
  have b27 : v 27 := u3x2 h.g38.c3398 (neg2 b608) (neg2 b61)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d11188 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 576 ∨ ¬ v 10 ∨ v 578 ∨ ¬ v 21 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b219 : v 219 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b119 : ¬ v 119 := u2x0 h.g8.c682 (neg2 b101)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b317 : ¬ v 317 := u6x1 (d10205 v h) b24 b576 b578 b575 (neg2 b93)
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b91 : ¬ v 91 := u2x1 h.g13.c1203 (neg2 b248)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b608 : v 608 := u5x2 (d10263 v h) b317 b610 (neg2 b101) b607
  have b29 : v 29 := u3x2 h.g38.c3400 (neg2 b608) (neg2 b63)
  have b30 : ¬ v 30 := u4x3 h.g4.c331 (neg2 b21) (neg2 b22) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b117 : ¬ v 117 := u2x0 h.g7.c677 b30
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d11189 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 10 ∨ v 578 ∨ ¬ v 21 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ v 444 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b219 : ¬ v 219 := u9x0 (d11188 v h) b576 (neg2 b10) b578 (neg2 b21) (neg2 b3) b9 (neg2 b22) (neg2 b539)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b20 : ¬ v 20 := u4x2 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b21)
  have b6 : ¬ v 6 := u10x2 (d11186 v h) (neg2 b8) b576 (neg2 b10) (neg2 b21) (neg2 b61) (neg2 b3) (neg2 b69) b444 (neg2 b539)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  exact u2x2 h.g11.c943 (neg2 b184) b100

theorem d11190 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 414 ∨ ¬ v 21 ∨ v 543 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ v 444 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b359 : ¬ v 359 := u3x1 h.g25.c2196 (neg2 b414) b14
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b576 : v 576 := u10x0 (d11189 v h) (neg2 b10) b578 (neg2 b21) (neg2 b61) (neg2 b3) b9 b444 (neg2 b22) (neg2 b539)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b544 : ¬ v 544 := u3x0 h.g31.c2725 (neg2 b65) b14
  have b6 : ¬ v 6 := u4x0 h.g2.c183 (neg2 b10) (neg2 b19) (neg2 b21)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d11191 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 19 ∨ ¬ v 65 ∨ v 10 ∨ ¬ v 414 ∨ ¬ v 381 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 379 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b543 : ¬ v 543 := u3x0 h.g31.c2716 (neg2 b381) b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  have b469 : ¬ v 469 := u2x0 h.g27.c2383 b287
  have b35 : v 35 := u5x2 (d9983 v h) (neg2 b61) b379 b522 b521
  have b39 : v 39 := u5x2 (d9993 v h) (neg2 b65) (neg2 b381) b534 b533
  have b23 : v 23 := u5x2 (d9945 v h) (neg2 b65) (neg2 b381) b470 b469
  exact u4x4 h.g4.c353 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d11192 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 65 ∨ v 10 ∨ ¬ v 414 ∨ ¬ v 381 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 379 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b19 : v 19 := u3x2 h.g35.c3060 (neg2 b576) (neg2 b61)
  have b6 : v 6 := u10x0 (d11191 v h) (neg2 b19) (neg2 b65) b10 (neg2 b414) (neg2 b381) (neg2 b61) (neg2 b3) b379 (neg2 b539)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b66 : ¬ v 66 := u3x1 h.g35.c3064 (neg2 b576) b24
  exact u2x2 h.g37.c3247 b382 b66

theorem d11194 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ ¬ v 6 ∨ v 538 ∨ v 586 ∨ ¬ v 21 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b254 : v 254 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b584 : ¬ v 584 := u3x0 h.g36.c3146 (neg2 b66) b40
  have b537 : v 537 := u5x4 (d9999 v h) (neg2 b66) b379 b40 b538
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b299 : v 299 := u2x1 h.g30.c2646 (neg2 b537)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b37 : v 37 := u6x0 (d10219 v h) (neg2 b299) b586 (neg2 b95) b584 b583
  exact u4x4 h.g4.c359 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d11195 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 576 ∨ ¬ v 61 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b85 : ¬ v 85 := u2x1 h.g14.c1214 (neg2 b252)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b17 : ¬ v 17 := u4x2 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b22)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : ¬ v 102 := u7x1 (d11137 v h) (neg2 b88) b575 b576 (neg2 b93) (neg2 b61) (neg2 b539)
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d11196 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 538 ∨ v 544 ∨ v 586 ∨ ¬ v 329 ∨ ¬ v 21 ∨ v 543 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b254 : v 254 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b306 : ¬ v 306 := u2x0 h.g17.c1519 (neg2 b63)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b6 : ¬ v 6 := u9x1 (d11194 v h) (neg2 b254) b538 b586 (neg2 b21) (neg2 b3) b9 (neg2 b22) (neg2 b539)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u6x6 (d10048 v h) b38 (neg2 b95) b310 (neg2 b305) b307 b306

theorem d11197 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 381 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b543 : ¬ v 543 := u3x0 h.g31.c2716 (neg2 b381) b14
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b444 : ¬ v 444 := u4x0 (d11185 v h) (neg2 b22) b413 (neg2 b539)
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b414 : v 414 := u9x0 (d11187 v h) (neg2 b21) b411 (neg2 b61) (neg2 b3) (neg2 b63) (neg2 b22) b413 (neg2 b539)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b359 : ¬ v 359 := u3x1 h.g25.c2196 (neg2 b414) b14
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b10 : ¬ v 10 := u10x0 (d11190 v h) (neg2 b414) (neg2 b21) b543 (neg2 b61) (neg2 b3) b9 b444 (neg2 b22) (neg2 b539)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b254 : ¬ v 254 := u12x0 (d11196 v h) b538 b544 b586 (neg2 b329) (neg2 b21) b543 (neg2 b61) (neg2 b3) b9 (neg2 b22) (neg2 b539)
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b576 : v 576 := u7x1 (d11195 v h) (neg2 b252) (neg2 b61) (neg2 b3) (neg2 b69) (neg2 b22) (neg2 b539)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  exact u10x10 (d11192 v h) (neg2 b576) (neg2 b65) b10 (neg2 b414) (neg2 b381) (neg2 b61) (neg2 b3) b379 (neg2 b22) (neg2 b539)

theorem d11198 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 95 ∨ v 124 ∨ ¬ v 61 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b34 : v 34 := u3x2 h.g9.c771 (neg2 b138) (neg2 b95)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d11199 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 381 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : ¬ v 21 := u8x0 (d11197 v h) (neg2 b381) (neg2 b61) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b252 : ¬ v 252 := u7x0 (d11195 v h) b576 (neg2 b61) (neg2 b3) (neg2 b69) (neg2 b22) (neg2 b539)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b543 : ¬ v 543 := u3x0 h.g31.c2716 (neg2 b381) b14
  have b411 : ¬ v 411 := u3x0 (d11136 v h) (neg2 b381) (neg2 b539)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b347 : ¬ v 347 := u3x1 h.g25.c2194 (neg2 b414) b10
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b137 : v 137 := u8x0 (d11198 v h) (neg2 b95) b124 (neg2 b61) (neg2 b3) (neg2 b69) (neg2 b22) (neg2 b539)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b299 : ¬ v 299 := u6x1 (d10139 v h) b10 b546 b544 b543 (neg2 b85)
  have b537 : v 537 := u5x4 (d9999 v h) (neg2 b66) b379 b40 b538
  exact u2x2 h.g30.c2646 (neg2 b537) b299

theorem d11200 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 6 ∨ v 217 ∨ ¬ v 10 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b300 : ¬ v 300 := u3x0 h.g17.c1478 (neg2 b57) b9
  have b348 : ¬ v 348 := u3x0 h.g21.c1850 (neg2 b57) b9
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b537 : ¬ v 537 := u2x0 h.g30.c2646 b299
  have b538 : ¬ v 538 := u2x0 h.g30.c2649 b347
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b66 : ¬ v 66 := u5x0 (d9999 v h) b379 b40 b538 b537
  exact u2x2 h.g37.c3247 b382 b66

theorem d11201 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 62 ∨ ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ v 9 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b300 : ¬ v 300 := u3x0 h.g17.c1478 (neg2 b57) b9
  have b348 : ¬ v 348 := u3x0 h.g21.c1850 (neg2 b57) b9
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b37 : ¬ v 37 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b35)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b508 : ¬ v 508 := u3x0 h.g29.c2556 (neg2 b62) b36
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10092 v h) b9 (neg2 b84) b352 b349 b351 b348
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d11202 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 10 ∨ v 21 ∨ ¬ v 3 ∨ v 9 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b330 : ¬ v 330 := u2x0 h.g19.c1711 (neg2 b63)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b380 : v 380 := u2x1 h.g30.c2662 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b86 : ¬ v 86 := u5x0 (d11088 v h) (neg2 b137) (neg2 b2) (neg2 b69) (neg2 b1)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b6 : v 6 := u6x5 (d9836 v h) b79 (neg2 b72) b184 b183 b182
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b95 : ¬ v 95 := u10x0 (d11200 v h) (neg2 b6) b217 (neg2 b10) (neg2 b102) b303 b351 (neg2 b3) b9 (neg2 b539)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b7 : ¬ v 7 := u4x1 h.g0.c3 (neg2 b1) (neg2 b3) (neg2 b8)
  have b378 : ¬ v 378 := u3x1 h.g30.c2673 (neg2 b539) b7
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b35 : ¬ v 35 := u10x0 (d11201 v h) (neg2 b62) (neg2 b8) (neg2 b6) (neg2 b10) (neg2 b102) b303 b351 b9 (neg2 b539)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b33 : ¬ v 33 := u4x2 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b11 : ¬ v 11 := u4x0 h.g1.c110 (neg2 b13) (neg2 b38) (neg2 b39)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b414 : v 414 := u7x0 (d11073 v h) b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)
  have b18 : ¬ v 18 := u4x2 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b24)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  exact u7x7 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b333 b330

theorem d11204 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 15 ∨ v 273 ∨ ¬ v 10 ∨ ¬ v 3 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b272 : ¬ v 272 := u2x0 h.g14.c1270 (neg2 b90)
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b49)
  have b274 : ¬ v 274 := u2x0 h.g14.c1277 b56
  exact u6x6 (d9900 v h) b81 (neg2 b77) b273 b272 b53 b274

theorem d11205 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 6 ∨ v 199 ∨ ¬ v 3 ∨ ¬ v 69 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b197 : ¬ v 197 := u2x0 h.g11.c980 (neg2 b89)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  exact u6x6 (d11157 v h) (neg2 b41) (neg2 b6) b199 b197 (neg2 b3) (neg2 b539)

theorem d11206 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b21 : ¬ v 21 := u8x0 (d11197 v h) (neg2 b381) (neg2 b61) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b10 : v 10 := u8x0 (d11199 v h) (neg2 b381) (neg2 b61) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b137 : ¬ v 137 := u7x0 (d11202 v h) (neg2 b10) b21 (neg2 b3) b9 b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b95 : ¬ v 95 := u8x1 (d11198 v h) b137 b124 (neg2 b61) (neg2 b3) (neg2 b69) (neg2 b22) (neg2 b539)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b90 : ¬ v 90 := u6x0 (d11204 v h) (neg2 b15) b273 (neg2 b10) (neg2 b3) (neg2 b539)
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b89 : ¬ v 89 := u6x0 (d11205 v h) (neg2 b6) b199 (neg2 b3) (neg2 b69) (neg2 b539)
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d11207 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 254 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 3 ∨ ¬ v 63 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b35) (neg2 b37)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d11208 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ ¬ v 6 ∨ v 317 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b377 : ¬ v 377 := u3x1 h.g30.c2672 (neg2 b539) b5
  have b381 : ¬ v 381 := u7x0 (d11206 v h) (neg2 b61) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b18 : v 18 := u4x1 (d10470 v h) (neg2 b73) b137 b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b95 : ¬ v 95 := u8x1 (d11198 v h) b137 b124 (neg2 b61) (neg2 b3) (neg2 b69) (neg2 b22) (neg2 b539)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b612 : ¬ v 612 := u7x0 (d11207 v h) b254 (neg2 b6) (neg2 b61) (neg2 b3) (neg2 b63) (neg2 b539)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b90 : v 90 := u5x0 (d10112 v h) (neg2 b365) b367 b366 b369
  have b411 : v 411 := u5x4 (d10420 v h) (neg2 b65) b14 b414 b413
  have b49 : v 49 := u3x0 (d11034 v h) (neg2 b90) (neg2 b539)
  have b51 : v 51 := u10x1 (d11018 v h) (neg2 b411) (neg2 b49) (neg2 b90) b377 b16 (neg2 b15) b474 (neg2 b18) (neg2 b539)
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d11209 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 137 ∨ ¬ v 6 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ v 444 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b21 : v 21 := u7x2 (d11202 v h) (neg2 b137) (neg2 b10) (neg2 b3) b9 b413 (neg2 b539)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b576 : v 576 := u10x1 (d11186 v h) (neg2 b8) (neg2 b6) (neg2 b10) (neg2 b21) (neg2 b61) (neg2 b3) (neg2 b69) b444 (neg2 b539)
  exact u3x3 h.g35.c3060 (neg2 b576) (neg2 b61) b19

theorem d11210 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 608 ∨ ¬ v 65 ∨ ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : v 608 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b31 : v 31 := u3x2 h.g38.c3402 (neg2 b608) (neg2 b65)
  have b29 : v 29 := u3x2 h.g38.c3400 (neg2 b608) (neg2 b63)
  have b37 : v 37 := u3x2 h.g39.c3441 (neg2 b612) (neg2 b63)
  have b39 : v 39 := u3x2 h.g39.c3443 (neg2 b612) (neg2 b65)
  exact u4x4 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d11211 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 317 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b381 : ¬ v 381 := u7x0 (d11206 v h) (neg2 b61) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b366 : ¬ v 366 := u2x0 h.g22.c1983 (neg2 b63)
  have b444 : ¬ v 444 := u4x0 (d11185 v h) (neg2 b22) b413 (neg2 b539)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b80 : ¬ v 80 := u2x1 h.g30.c2666 (neg2 b539)
  have b137 : v 137 := u9x0 (d11208 v h) (neg2 b6) b317 (neg2 b61) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b16 : v 16 := u9x0 (d11209 v h) (neg2 b137) (neg2 b6) (neg2 b61) (neg2 b3) b9 b444 b413 (neg2 b539)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b382 : ¬ v 382 := u3x1 h.g31.c2676 (neg2 b539) b15
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b608 : v 608 := u5x2 (d10263 v h) b317 b610 (neg2 b101) b607
  have b29 : v 29 := u3x2 h.g38.c3400 (neg2 b608) (neg2 b63)
  have b27 : v 27 := u3x2 h.g38.c3398 (neg2 b608) (neg2 b61)
  have b612 : ¬ v 612 := u4x0 (d11210 v h) (neg2 b608) (neg2 b65) (neg2 b63)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b102 : ¬ v 102 := u4x3 (d10271 v h) b317 b614 b612
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1219 (neg2 b254) b102

theorem d11212 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ v 444 ∨ ¬ v 22 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b336 : ¬ v 336 := u2x0 h.g20.c1756 (neg2 b63)
  have b288 : ¬ v 288 := u2x0 h.g16.c1384 (neg2 b63)
  have b83 : ¬ v 83 := u2x1 h.g30.c2669 (neg2 b539)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c350 (neg2 b20) (neg2 b35) (neg2 b36)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b292 : ¬ v 292 := u3x0 h.g16.c1419 (neg2 b100) b19
  have b340 : ¬ v 340 := u3x0 h.g20.c1791 (neg2 b100) b19
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b443 : v 443 := u12x7 (d5052 v h) (neg2 b85) b292 b340 b291 b339 b289 b337 b336 b288 b444 b6
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  exact u3x3 h.g30.c2672 (neg2 b539) (neg2 b377) b5

theorem d11213 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 317 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b321 : v 321 := u6x5 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b319
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b40 : v 40 := u3x2 h.g18.c1641 (neg2 b321) (neg2 b95)
  exact u4x4 h.g2.c242 (neg2 b6) (neg2 b16) (neg2 b35) (neg2 b40)

theorem d11214 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b318 : ¬ v 318 := u2x0 h.g18.c1611 (neg2 b63)
  have b444 : ¬ v 444 := u4x0 (d11185 v h) (neg2 b22) b413 (neg2 b539)
  have b82 : ¬ v 82 := u2x1 h.g30.c2668 (neg2 b539)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b6 : v 6 := u7x0 (d11212 v h) (neg2 b61) (neg2 b3) b9 b444 (neg2 b22) (neg2 b539)
  have b317 : v 317 := u8x1 (d11211 v h) (neg2 b6) (neg2 b61) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b16 : ¬ v 16 := u6x0 (d11213 v h) (neg2 b317) (neg2 b6) (neg2 b3) b9 (neg2 b539)
  have b137 : ¬ v 137 := u9x1 (d11209 v h) b16 (neg2 b6) (neg2 b61) (neg2 b3) b9 b444 b413 (neg2 b539)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  have b15 : v 15 := u6x0 (d10059 v h) (neg2 b84) (neg2 b317) b318 b319 b321
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b199 : v 199 := u6x2 (d11205 v h) (neg2 b89) (neg2 b6) (neg2 b3) (neg2 b69) (neg2 b539)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u2x2 h.g11.c987 (neg2 b199) b48

theorem d11215 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 9 ∨ ¬ v 22 ∨ v 413 ∨ ¬ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b70 : ¬ v 70 := u2x0 (d9097 v h) (neg2 b1)
  have b58 : ¬ v 58 := u2x1 h.g30.c2663 (neg2 b539)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b379 : ¬ v 379 := u3x1 h.g30.c2674 (neg2 b539) b9
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b173 : v 173 := u3x0 (d11147 v h) (neg2 b69) (neg2 b1)
  have b13 : v 13 := u2x0 (d11127 v h) (neg2 b539)
  have b81 : ¬ v 81 := u2x1 h.g30.c2667 (neg2 b539)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g30.c2664 (neg2 b539)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g30.c2665 (neg2 b539)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b61 : ¬ v 61 := u6x0 (d11214 v h) (neg2 b3) b9 (neg2 b22) b413 (neg2 b539)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b5 : v 5 := u3x2 h.g30.c2672 (neg2 b539) (neg2 b377)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b15 : ¬ v 15 := u4x1 h.g0.c7 (neg2 b1) (neg2 b3) (neg2 b16)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d11219 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 88 ∨ v 351 ∨ v 303 ∨ v 508 ∨ ¬ v 102 ∨ v 301 ∨ v 349 ∨ v 507 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  exact u12x12 (d6878 v h) (neg2 b88) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37

theorem d11231 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 367 ∨ v 319 ∨ v 608 ∨ ¬ v 87 ∨ ¬ v 101 ∨ v 321 ∨ v 369 ∨ v 607 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b317 : ¬ v 317 := u6x2 (d10058 v h) b32 (neg2 b87) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10114 v h) b32 (neg2 b87) b367 b366 b369
  have b610 : v 610 := u5x1 (d10263 v h) b317 b608 (neg2 b101) b607
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d11234 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 32 ∨ v 4 ∨ v 8 ∨ ¬ v 92 ∨ ¬ v 382 ∨ v 413 ∨ v 16 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b506 : ¬ v 506 := u2x0 h.g29.c2524 (neg2 b365)
  have b414 : ¬ v 414 := u3x0 h.g25.c2197 (neg2 b365) b16
  have b574 : ¬ v 574 := u3x0 h.g34.c3039 (neg2 b365) b16
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b505 : v 505 := u5x3 (d9972 v h) b62 (neg2 b382) b32 b506
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b293 : v 293 := u2x1 h.g29.c2520 (neg2 b505)
  exact u6x6 (d10193 v h) b8 (neg2 b293) b574 b572 b571 (neg2 b92)

theorem d11240 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 102 ∨ v 4 ∨ v 414 ∨ v 8 ∨ v 413 ∨ v 3 ∨ ¬ v 92 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b365 : ¬ v 365 := u9x0 (d11234 v h) b32 b4 b8 (neg2 b92) (neg2 b382) b413 b16 b3
  have b475 : ¬ v 475 := u3x0 h.g27.c2424 (neg2 b382) b32
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b477 : ¬ v 477 := u3x0 h.g28.c2441 (neg2 b317) b32
  have b574 : v 574 := u6x2 (d10194 v h) (neg2 b317) b16 b572 b571 (neg2 b92)
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  exact u3x3 h.g34.c3036 (neg2 b574) (neg2 b341) b8

theorem d11245 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 317 ∨ ¬ v 329 ∨ ¬ v 60 ∨ v 571 ∨ ¬ v 92 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  exact u6x6 (d10194 v h) (neg2 b317) b16 b574 b572 b571 (neg2 b92)

theorem d11246 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 60 ∨ v 612 ∨ ¬ v 102 ∨ v 3 ∨ ¬ v 92 ∨ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1143 (neg2 b60)
  have b73 : v 73 := u2x0 h.g10.c867 (neg2 b60)
  have b72 : v 72 := u2x0 h.g8.c729 (neg2 b60)
  have b136 : ¬ v 136 := u2x0 h.g8.c753 (neg2 b60)
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b365 : ¬ v 365 := u3x1 h.g25.c2197 (neg2 b414) b16
  have b454 : ¬ v 454 := u2x0 h.g26.c2343 (neg2 b329)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b4 : v 4 := u7x0 (d11245 v h) (neg2 b317) (neg2 b329) (neg2 b60) b571 (neg2 b92) b16
  have b18 : ¬ v 18 := u4x2 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b22)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b107 : ¬ v 107 := u2x0 h.g7.c648 (neg2 b85)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b58 : v 58 := u6x0 (d9784 v h) (neg2 b72) b109 b108 b3 b107
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b19 : ¬ v 19 := u4x2 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b22)
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  have b453 : v 453 := u5x2 (d9929 v h) (neg2 b60) (neg2 b376) b18 b454
  exact u2x2 h.g26.c2339 (neg2 b453) b287

theorem d11247 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 19 ∨ v 443 ∨ v 575 ∨ ¬ v 93 ∨ v 576 ∨ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b445 : v 445 := u5x2 (d10344 v h) (neg2 b329) b18 b443 b444
  have b287 : ¬ v 287 := u6x1 (d10203 v h) b19 b576 b578 b575 (neg2 b93)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d11251 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 445 ∨ ¬ v 578 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b578 : v 578 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b323 : ¬ v 323 := u3x1 h.g35.c3074 (neg2 b578) b17
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d11293 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 17 ∨ ¬ v 374 ∨ v 69 ∨ v 550 ∨ v 578 ∨ ¬ v 444 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b576 : ¬ v 576 := u3x0 h.g35.c3060 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b93 : ¬ v 93 := u5x4 (d10482 v h) (neg2 b275) b17 b576 b578
  have b86 : ¬ v 86 := u5x2 (d10477 v h) (neg2 b275) b17 b548 b550
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u6x6 (d10515 v h) b69 b70 b172 b173 (neg2 b444) (neg2 b374)

theorem d11297 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 616 ∨ ¬ v 103 ∨ ¬ v 63 ∨ v 9 ∨ v 10 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inl z))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b397 : ¬ v 397 := u2x0 h.g24.c2111 b45
  have b429 : ¬ v 429 := u2x0 h.g25.c2237 b45
  have b398 : v 398 := u5x4 (d9721 v h) (neg2 b63) (neg2 b379) b9 b397
  have b430 : v 430 := u5x3 (d9913 v h) (neg2 b63) (neg2 b379) b10 b429
  have b323 : v 323 := u2x1 h.g24.c2112 (neg2 b398)
  have b329 : v 329 := u2x1 h.g25.c2238 (neg2 b430)
  have b41 : v 41 := u4x0 (d10468 v h) (neg2 b323) (neg2 b103) b616
  have b42 : v 42 := u5x0 (d10285 v h) (neg2 b329) (neg2 b103) b615 b616
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d11298 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 15 ∨ ¬ v 16 ∨ v 422 ∨ v 390 ∨ v 43 ∨ ¬ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b421 : ¬ v 421 := u2x0 h.g25.c2215 b43
  have b389 : ¬ v 389 := u2x0 h.g23.c2089 b43
  have b5 : v 5 := u5x3 (d9717 v h) (neg2 b61) (neg2 b377) b390 b389
  have b6 : v 6 := u5x2 (d9905 v h) (neg2 b61) (neg2 b377) b422 b421
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11303 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 445 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x2 h.g24.c2188 (neg2 b413) (neg2 b311)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11332 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 35 ∨ ¬ v 508 ∨ ¬ v 444 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  exact u4x4 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d11338 (v : Nat → Prop) (h : Inputs v) : ¬ v 588 ∨ ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 61 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b588 : v 588 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u3x2 h.g36.c3183 (neg2 b588) (neg2 b61)
  have b46 : v 46 := u3x2 h.g36.c3186 (neg2 b588) (neg2 b64)
  exact u4x4 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b43) (neg2 b46)

theorem d11352 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 138 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr z))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  exact u3x3 h.g8.c761 (neg2 b137) (neg2 b84) b2

theorem d11358 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 92 ∨ v 2 ∨ ¬ v 61 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b173 : ¬ v 173 := u3x0 h.g10.c907 (neg2 b92) b6
  have b69 : ¬ v 69 := u3x2 (d9463 v h) b6 (neg2 b92)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b68 : v 68 := u4x1 (d10402 v h) (neg2 b61) b69 b70
  have b136 : v 136 := u4x2 (d10383 v h) (neg2 b61) b137 b138
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  exact u3x3 h.g8.c754 (neg2 b136) (neg2 b58) b2

theorem d11360 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 84 ∨ v 574 ∨ v 542 ∨ v 572 ∨ v 12 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b539 : ¬ v 539 := u2x0 h.g30.c2663 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  exact u6x6 (d10192 v h) b12 (neg2 b305) b574 b572 b571 (neg2 b92)

theorem d11364 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 574 ∨ v 572 ∨ v 4 ∨ v 12 ∨ v 434 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inl z))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b433 : ¬ v 433 := u2x0 h.g25.c2247 (neg2 b305)
  have b571 : v 571 := u6x4 (d10192 v h) b12 (neg2 b305) b574 b572 (neg2 b92)
  have b376 : ¬ v 376 := u3x1 h.g34.c3009 (neg2 b571) b4
  have b380 : ¬ v 380 := u3x1 h.g34.c3013 (neg2 b571) b12
  have b64 : ¬ v 64 := u5x0 (d9919 v h) b376 b12 b434 b433
  exact u2x2 h.g30.c2653 b380 b64

theorem d11380 (v : Nat → Prop) (h : Inputs v) : v 572 ∨ ¬ v 92 ∨ v 402 ∨ v 574 ∨ v 4 ∨ v 414 ∨ v 3 ∨ v 11 ∨ v 571 ∨ ¬ v 380 := by
  apply Classical.byContradiction
  intro rejected
  have b572 : ¬ v 572 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b281 : ¬ v 281 := u6x0 (d10197 v h) b4 b574 b572 b571 (neg2 b92)
  have b275 : ¬ v 275 := u5x1 (d10481 v h) b3 b574 b572 (neg2 b92)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b59 : ¬ v 59 := u4x0 (d10474 v h) b3 b414 b413
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d11384 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ ¬ v 61 ∨ ¬ v 19 ∨ ¬ v 18 ∨ ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g31.c2681 (neg2 b540) (neg2 b61)
  have b2 : v 2 := u3x2 h.g31.c2680 (neg2 b540) (neg2 b60)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18) (neg2 b19)

theorem d11388 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 445 ∨ v 539 ∨ v 540 ∨ v 542 ∨ ¬ v 84 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b5 : v 5 := u6x0 (d10129 v h) (neg2 b287) b542 b540 b539 (neg2 b84)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b13 : v 13 := u6x0 (d10131 v h) (neg2 b311) b542 b540 b539 (neg2 b84)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d11399 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ ¬ v 18 ∨ ¬ v 376 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b539 : v 539 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : v 1 := u2x1 (d8414 v h) (neg2 b539)
  have b2 : v 2 := u3x2 h.g30.c2671 (neg2 b539) (neg2 b376)
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d11403 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 19 ∨ ¬ v 6 ∨ v 243 ∨ ¬ v 92 ∨ v 108 ∨ v 258 ∨ ¬ v 353 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b69 : v 69 := u4x3 (d10472 v h) b3 (neg2 b72) b68
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b354 : ¬ v 354 := u3x0 h.g21.c1896 (neg2 b72) b12
  have b358 : v 358 := u6x5 (d10104 v h) b12 (neg2 b92) b354 b355 (neg2 b353)
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b16 : v 16 := u2x1 h.g7.c655 (neg2 b109)
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b33 : ¬ v 33 := u4x2 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b38)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b11 : v 11 := u3x2 h.g21.c1925 (neg2 b358) (neg2 b98)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d11404 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 64 ∨ v 571 ∨ v 411 ∨ v 4 ∨ ¬ v 92 ∨ v 414 ∨ ¬ v 353 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b574 : ¬ v 574 := u3x0 h.g34.c3038 (neg2 b353) b12
  have b413 : v 413 := u5x3 (d10419 v h) (neg2 b64) b12 b414 b411
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u6x6 (d10197 v h) (neg2 b281) b4 b574 b572 b571 (neg2 b92)

theorem d11405 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 414 ∨ ¬ v 138 ∨ v 5 ∨ ¬ v 353 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b22 : ¬ v 22 := u9x0 (d11403 v h) (neg2 b19) (neg2 b6) b243 (neg2 b92) b108 b258 (neg2 b353) (neg2 b575)
  have b354 : ¬ v 354 := u3x0 h.g21.c1897 (neg2 b73) b22
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b358 : v 358 := u6x5 (d10100 v h) b22 (neg2 b93) b354 b355 (neg2 b353)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b12 : v 12 := u8x0 (d11404 v h) (neg2 b64) b571 b411 b4 (neg2 b92) b414 (neg2 b353)
  have b35 : ¬ v 35 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b38)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b291 : v 291 := u7x3 (d10023 v h) b5 (neg2 b84) b292 b289 b288 (neg2 b287)
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b42 : v 42 := u3x2 h.g9.c772 (neg2 b138) (neg2 b96)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d11406 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 5 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b329 : ¬ v 329 := u3x1 h.g31.c2696 (neg2 b542) b2
  have b138 : v 138 := u4x3 (d10389 v h) b2 b137 b136
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b19 : ¬ v 19 := u9x0 (d11405 v h) b414 (neg2 b138) b5 (neg2 b353) (neg2 b84) (neg2 b287) (neg2 b18) (neg2 b575)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b292 : v 292 := u7x2 (d10023 v h) b5 (neg2 b84) b291 b289 b288 (neg2 b287)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b35 : v 35 := u3x2 h.g16.c1421 (neg2 b292) (neg2 b102)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b11 : v 11 := u3x2 h.g23.c2069 (neg2 b375) (neg2 b353)
  have b1 : v 1 := u3x2 h.g31.c2695 (neg2 b542) (neg2 b323)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b358 : v 358 := u6x5 (d10100 v h) b22 (neg2 b93) b354 b355 (neg2 b353)
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b46 : v 46 := u3x2 h.g22.c1930 (neg2 b358) (neg2 b103)
  have b43 : ¬ v 43 := u4x2 h.g6.c520 (neg2 b35) (neg2 b38) (neg2 b46)
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  exact u4x4 (d10468 v h) b41 (neg2 b323) (neg2 b103) b616

theorem d11407 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 6 ∨ v 243 ∨ v 134 ∨ v 109 ∨ ¬ v 292 ∨ v 91 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b358 : v 358 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b35 : v 35 := u3x2 h.g16.c1421 (neg2 b292) (neg2 b102)
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b46 : v 46 := u3x2 h.g22.c1930 (neg2 b358) (neg2 b103)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b51 : v 51 := u3x2 h.g16.c1422 (neg2 b292) (neg2 b104)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b54 : ¬ v 54 := u4x3 h.g6.c583 (neg2 b45) (neg2 b46) (neg2 b53)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b3 : v 3 := u6x4 (d9784 v h) b58 (neg2 b72) b109 b108 b107
  have b49 : v 49 := u6x4 (d9804 v h) b58 (neg2 b77) b132 b133 b134
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

end Cached8101.AsymSevenEight
