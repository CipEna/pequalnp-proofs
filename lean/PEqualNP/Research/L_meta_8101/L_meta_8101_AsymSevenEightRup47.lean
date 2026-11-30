import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup46

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d20471 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 87 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b3 : v 3 := u6x0 (d20470 v h) (neg2 b576) b60 b444 b18 b10
  have b29 : ¬ v 29 := u5x1 (d20468 v h) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b7 : v 7 := u7x5 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b101 b212
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  exact u7x7 (d20457 v h) (neg2 b7) b63 b21 (neg2 b5) (neg2 b58) (neg2 b2) b444

theorem d20472 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b3 : v 3 := u6x0 (d20470 v h) (neg2 b576) b60 b444 b18 b10
  have b29 : ¬ v 29 := u5x1 (d20468 v h) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b5 : ¬ v 5 := u5x0 (d20471 v h) b87 b444 (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b21 : v 21 := u8x0 (d20464 v h) b5 b61 (neg2 b58) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  exact u10x10 (d18741 v h) b339 (neg2 b86) b289 b337 (neg2 b102) b35 b443 b19 b444 b291

theorem d20473 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b3 : v 3 := u6x0 (d20470 v h) (neg2 b576) b60 b444 b18 b10
  have b29 : ¬ v 29 := u5x1 (d20468 v h) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u4x0 (d20472 v h) b444 (neg2 b6) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b1 : ¬ v 1 := u4x0 h.g0.c2 (neg2 b5) (neg2 b3) (neg2 b6)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b87 : v 87 := u5x1 (d20471 v h) (neg2 b5) b444 (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u9x1 (d20414 v h) b8 b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b33 : v 33 := u8x0 (d20236 v h) b279 b327 b25 (neg2 b87) (neg2 b102) b1 (neg2 b58)
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  exact u8x8 (d20154 v h) b35 b63 b34 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)

theorem d20474 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d20473 v h) b444 (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b27 : v 27 := u4x0 (d20472 v h) b444 (neg2 b6) (neg2 b9)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b3 : v 3 := u6x0 (d20470 v h) (neg2 b576) b60 b444 b18 b10
  have b29 : ¬ v 29 := u5x1 (d20468 v h) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  exact u8x8 (d19632 v h) b81 b88 b263 (neg2 b27) b10 b29 b253 (neg2 b6)

theorem d20475 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b2 : v 2 := u4x0 (d20338 v h) b444 (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b576 : v 576 := u5x1 (d20453 v h) b60 b444 (neg2 b6) (neg2 b9)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b31 : v 31 := u2x0 (d18708 v h) (neg2 b65)
  have b3 : v 3 := u6x0 (d20470 v h) (neg2 b576) b60 b444 b18 b10
  have b29 : ¬ v 29 := u5x1 (d20468 v h) (neg2 b3) b444 (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b378 : v 378 := u2x1 (d17489 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b377 : v 377 := u3x0 (d4092 v h) b69 (neg2 b172)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b27 : v 27 := u4x0 (d20472 v h) b444 (neg2 b6) (neg2 b9)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b5 : ¬ v 5 := u4x0 (d20473 v h) b444 (neg2 b6) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b21 : v 21 := u4x0 (d20474 v h) b444 (neg2 b6) (neg2 b9)
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b35 : ¬ v 35 := u3x0 (d18657 v h) (neg2 b8) (neg2 b6)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  exact u15x15 (d20381 v h) b35 (neg2 b27) b253 b29 (neg2 b78) (neg2 b172) (neg2 b68) b19 b289 b337 (neg2 b377) b444 b443 (neg2 b6) b10

theorem d20476 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b29 : v 29 := u3x1 (d18844 v h) (neg2 b101) b243
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 (d18686 v h) b32
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b507 : ¬ v 507 := u3x0 h.g29.c2550 (neg2 b382) b40
  have b179 : ¬ v 179 := u7x0 (d18201 v h) b118 b25 b58 b243 (neg2 b29) (neg2 b69)
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b37 : ¬ v 37 := u7x0 (d20080 v h) (neg2 b29) (neg2 b13) b192 b172 (neg2 b444) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b379 : ¬ v 379 := u10x1 (d14012 v h) (neg2 b102) b508 b612 b34 b37 b10 b411 b507 b60
  have b21 : v 21 := u9x2 (d15140 v h) b508 b10 b304 b352 b576 b507 b18 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g29.c2529 b379
  exact u10x10 (d6592 v h) b78 (neg2 b21) b26 b149 b154 b153 (neg2 b29) (neg2 b61) b148 b18

theorem d20477 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 612 ∨ v 8 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b37 : v 37 := u12x2 (d20298 v h) (neg2 b102) b612 b8 (neg2 b58) b2 b508 (neg2 b379) b34 (neg2 b444) (neg2 b6) b10
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b13 : ¬ v 13 := u7x2 (d20080 v h) (neg2 b37) (neg2 b29) b192 b172 (neg2 b444) (neg2 b9)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d20478 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 2 ∨ v 35 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 58 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b37 : ¬ v 37 := u7x0 (d20080 v h) (neg2 b29) (neg2 b13) b192 b172 (neg2 b444) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b39)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d20479 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 612 ∨ v 8 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : ¬ v 40 := u3x1 (d18666 v h) (neg2 b24) (neg2 b20)
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u3x3 (d18672 v h) (neg2 b53) (neg2 b37) (neg2 b52)

theorem d20480 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 102 ∨ ¬ v 2 ∨ v 612 ∨ v 508 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d20481 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 35 ∨ v 8 ∨ v 21 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b93 : ¬ v 93 := u9x0 (d20479 v h) (neg2 b86) (neg2 b2) b612 b8 b21 (neg2 b58) (neg2 b6) (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b37 : v 37 := u10x4 (d18747 v h) b304 (neg2 b95) b301 b349 b21 b352 b508 (neg2 b86) b507
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b40 : ¬ v 40 := u4x3 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37)
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u3x3 (d18672 v h) (neg2 b53) (neg2 b37) (neg2 b52)

theorem d20482 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ ¬ v 34 ∨ v 193 ∨ v 178 ∨ ¬ v 2 ∨ v 35 ∨ v 5 ∨ ¬ v 58 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  exact u4x4 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34) (neg2 b38)

theorem d20483 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 95 ∨ v 193 ∨ v 178 ∨ v 301 ∨ v 349 ∨ ¬ v 86 ∨ ¬ v 2 ∨ v 35 ∨ v 508 ∨ v 21 ∨ v 5 ∨ ¬ v 58 ∨ v 79 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b100 : v 100 := u9x0 (d20482 v h) (neg2 b34) b193 b178 (neg2 b2) b35 b5 (neg2 b58) b79
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  exact u10x10 (d18747 v h) b304 (neg2 b95) b301 b349 b37 b21 b352 b508 (neg2 b86) b507

theorem d20484 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ ¬ v 23 ∨ v 17 ∨ ¬ v 12 ∨ ¬ v 14 ∨ v 193 ∨ v 178 ∨ ¬ v 86 ∨ v 35 ∨ v 508 ∨ v 21 ∨ v 5 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 3 ∨ v 547 ∨ v 548 ∨ ¬ v 20 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b7 : ¬ v 7 := u3x0 (d18717 v h) (neg2 b11) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b33 : ¬ v 33 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b38)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : ¬ v 299 := u6x1 (d10150 v h) b21 (neg2 b86) b548 b547 b550
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20485 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 100 ∨ ¬ v 243 ∨ ¬ v 136 ∨ ¬ v 2 ∨ v 69 ∨ v 21 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u11x11 (d17829 v h) (neg2 b100) b283 b331 (neg2 b136) (neg2 b243) (neg2 b444) b21 b18 (neg2 b2) b69 (neg2 b9)

theorem d20486 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 19 ∨ v 8 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b2 : v 2 := u8x0 (d20477 v h) b612 b8 b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u8x0 (d20478 v h) (neg2 b2) b35 b21 (neg2 b29) (neg2 b58) (neg2 b6) (neg2 b9)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b93 : ¬ v 93 := u9x0 (d20479 v h) (neg2 b86) (neg2 b2) b612 b8 b21 (neg2 b58) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b102 : ¬ v 102 := u10x0 (d20481 v h) (neg2 b86) (neg2 b2) b35 b8 b21 b5 (neg2 b58) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b34 : ¬ v 34 := u15x0 (d20483 v h) (neg2 b95) b193 b178 b301 b349 (neg2 b86) (neg2 b2) b35 b508 b21 b5 (neg2 b58) b79 (neg2 b9)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b12 : v 12 := u10x1 (d17840 v h) b34 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b17 : ¬ v 17 := u8x3 (d20165 v h) b102 b252 b257 b81 (neg2 b3) b21 b10
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b22 : ¬ v 22 := u4x2 h.g2.c194 (neg2 b12) (neg2 b14) (neg2 b23)
  have b100 : v 100 := u19x0 (d20484 v h) (neg2 b23) b17 (neg2 b12) (neg2 b14) b193 b178 (neg2 b86) b35 b508 b21 b5 (neg2 b58) b59 (neg2 b3) b547 b548 (neg2 b20) b79
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  have b37 : v 37 := u10x4 (d18747 v h) b304 (neg2 b95) b301 b349 b21 b352 b508 (neg2 b86) b507
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b4 : v 4 := u9x0 (d20485 v h) (neg2 b100) (neg2 b243) (neg2 b136) (neg2 b2) b69 b21 (neg2 b6) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  exact u9x9 (d15847 v h) b19 (neg2 b100) (neg2 b86) b22 (neg2 b61) b550 b606 b603 b547

theorem d20487 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 40 ∨ v 39 ∨ ¬ v 93 ∨ v 508 ∨ v 507 ∨ v 575 ∨ v 576 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b509 : ¬ v 509 := u6x4 (d12628 v h) b39 b576 (neg2 b614) b575 (neg2 b93)
  exact u5x5 (d10123 v h) b40 (neg2 b365) b509 b508 b507

theorem d20489 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ v 33 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b513 : ¬ v 513 := u2x0 h.g29.c2581 (neg2 b275)
  have b347 : ¬ v 347 := u6x0 (d17572 v h) (neg2 b275) (neg2 b68) b17 b21 (neg2 b444)
  have b514 : v 514 := u4x2 (d9770 v h) b63 b513 b33
  exact u2x2 h.g29.c2583 (neg2 b514) b347

theorem d20490 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 7 ∨ ¬ v 35 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u3x3 (d18675 v h) (neg2 b51) (neg2 b52) (neg2 b35)

theorem d20491 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 93 ∨ ¬ v 35 ∨ v 8 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b34) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b78 : v 78 := u5x1 (d18841 v h) b26 b154 b152 b153
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b88 : ¬ v 88 := u10x1 (d11219 v h) b37 b351 b303 b508 (neg2 b102) b301 b349 b507 (neg2 b61)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b95 : v 95 := u11x0 (d18589 v h) b88 b252 (neg2 b29) b81 (neg2 b377) b59 (neg2 b27) b5 (neg2 b6) b10
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : ¬ v 40 := u3x1 (d18666 v h) (neg2 b24) (neg2 b20)
  have b614 : ¬ v 614 := u8x0 (d20487 v h) b40 b39 (neg2 b93) b508 b507 b575 b576
  have b612 : v 612 := u9x6 (d12207 v h) b614 b373 (neg2 b378) b7 b37 b33 b508 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b87 : ¬ v 87 := u8x1 (d17745 v h) b33 b328 b280 b25 (neg2 b95) b1 (neg2 b58)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : v 213 := u5x0 (d18869 v h) b7 (neg2 b58) b214 b212
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b275 : v 275 := u6x0 (d20490 v h) b7 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b582 : v 582 := u5x2 (d10483 v h) b25 (neg2 b275) (neg2 b94) b580
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  exact u5x5 (d10125 v h) b39 (neg2 b359) b509 b508 b507

theorem d20492 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 15 ∨ ¬ v 66 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b410 : v 410 := u5x3 (d9727 v h) (neg2 b66) (neg2 b382) b409 b15
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b56 : v 56 := u2x1 h.g24.c2147 (neg2 b410)
  exact u4x4 h.g5.c494 (neg2 b27) (neg2 b32) (neg2 b51) (neg2 b56)

theorem d20493 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 35 ∨ v 8 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b34 : ¬ v 34 := u9x0 (d20491 v h) (neg2 b93) (neg2 b35) b8 b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b275 : v 275 := u6x0 (d20492 v h) b15 (neg2 b66) b5 (neg2 b58) (neg2 b61)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b17 : v 17 := u6x1 (d20489 v h) (neg2 b275) b33 (neg2 b68) b21 (neg2 b444)
  have b329 : ¬ v 329 := u5x1 (d10126 v h) b34 b509 b508 b507
  exact u9x9 (d18380 v h) b329 (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)

theorem d20494 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 556 ∨ v 95 ∨ v 257 ∨ v 37 ∨ v 33 ∨ ¬ v 68 ∨ v 21 ∨ v 507 ∨ ¬ v 3 ∨ ¬ v 444 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b17 : v 17 := u6x1 (d20489 v h) (neg2 b275) b33 (neg2 b68) b21 (neg2 b444)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b252 : v 252 := u8x6 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b10
  have b558 : ¬ v 558 := u3x0 h.g33.c2863 (neg2 b347) b37
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  exact u5x5 (d10479 v h) (neg2 b275) b33 b558 b556 (neg2 b88)

theorem d20495 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 301 ∨ v 349 ∨ ¬ v 86 ∨ v 178 ∨ ¬ v 35 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b275 : ¬ v 275 := u12x0 (d20494 v h) b556 b95 b257 b37 b33 (neg2 b68) b21 b507 (neg2 b3) (neg2 b444) b10
  have b7 : v 7 := u6x1 (d20490 v h) b275 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : ¬ v 66 := u6x2 (d20492 v h) b275 b15 b5 (neg2 b58) (neg2 b61)
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d20496 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 39 ∨ v 26 ∨ v 608 ∨ v 552 ∨ v 580 ∨ v 33 ∨ v 8 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 58 ∨ v 25 ∨ ¬ v 3 ∨ v 60 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b17 : v 17 := u6x1 (d20489 v h) (neg2 b275) b33 (neg2 b68) b21 (neg2 b444)
  have b359 : ¬ v 359 := u5x1 (d10125 v h) b39 b509 b508 b507
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  exact u8x8 (d17523 v h) (neg2 b275) b608 b552 b580 b610 b554 b582 b25

theorem d20497 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 8 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b35 : v 35 := u8x0 (d20486 v h) b19 b8 b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b93 : ¬ v 93 := u8x0 (d20493 v h) (neg2 b35) b8 b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b102 : ¬ v 102 := u11x0 (d20495 v h) b301 b349 (neg2 b86) b178 (neg2 b35) b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b39 : ¬ v 39 := u3x0 (d18674 v h) (neg2 b23) (neg2 b20)
  have b275 : ¬ v 275 := u15x0 (d20496 v h) b39 b26 b608 b552 b580 b33 b8 (neg2 b68) b21 (neg2 b58) b25 (neg2 b3) b60 (neg2 b444)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b7 : v 7 := u6x1 (d20490 v h) b275 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b34 : ¬ v 34 := u3x0 (d18653 v h) (neg2 b7) (neg2 b2)
  have b13 : ¬ v 13 := u4x1 h.g0.c49 (neg2 b7) (neg2 b20) (neg2 b23)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b414 : v 414 := u5x0 (d10499 v h) b411 (neg2 b68) (neg2 b136) (neg2 b375)
  have b12 : v 12 := u10x1 (d17840 v h) b34 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b359 : ¬ v 359 := u3x1 h.g23.c2070 (neg2 b375) b13
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b311 : ¬ v 311 := u3x1 h.g29.c2566 (neg2 b509) b39
  have b305 : ¬ v 305 := u3x1 h.g29.c2565 (neg2 b509) b38
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  exact u9x9 (d15857 v h) b19 b305 b311 (neg2 b68) (neg2 b61) b550 b578 b547 b575

theorem d20498 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b19 : v 19 := u7x0 (d20497 v h) b8 b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u3x0 (d18713 v h) (neg2 b20) (neg2 b19)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b2 : v 2 := u8x0 (d20477 v h) b612 b8 b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u8x0 (d20478 v h) (neg2 b2) b35 b21 (neg2 b29) (neg2 b58) (neg2 b6) (neg2 b9)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b93 : ¬ v 93 := u9x0 (d20479 v h) (neg2 b86) (neg2 b2) b612 b8 b21 (neg2 b58) (neg2 b6) (neg2 b9)
  have b102 : ¬ v 102 := u10x0 (d20481 v h) (neg2 b86) (neg2 b2) b35 b8 b21 b5 (neg2 b58) (neg2 b6) (neg2 b9)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b34 : ¬ v 34 := u15x0 (d20483 v h) (neg2 b95) b193 b178 b301 b349 (neg2 b86) (neg2 b2) b35 b508 b21 b5 (neg2 b58) b79 (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  exact u8x8 (d18436 v h) b81 b102 b252 b21 (neg2 b19) b257 (neg2 b6) b10

theorem d20499 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b8 : v 8 := u6x0 (d20498 v h) b21 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b275 : ¬ v 275 := u6x0 (d20489 v h) b17 b33 (neg2 b68) b21 (neg2 b444)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u7x7 (d16503 v h) (neg2 b299) b578 b550 b576 b548 b21 (neg2 b68)

theorem d20500 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 584 ∨ v 7 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 61 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b275 : v 275 := u6x0 (d20490 v h) b7 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b323 : ¬ v 323 := u5x1 (d19699 v h) (neg2 b275) b33 b612 b584
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u3x3 (d18669 v h) (neg2 b43) (neg2 b44) (neg2 b35)

theorem d20501 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 8 ∨ v 35 ∨ v 508 ∨ v 544 ∨ v 37 ∨ ¬ v 58 ∨ ¬ v 3 ∨ v 60 ∨ ¬ v 444 ∨ v 138 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b102 : ¬ v 102 := u12x0 (d20298 v h) b612 b37 b8 (neg2 b58) b2 b508 (neg2 b379) b34 (neg2 b444) (neg2 b6) b10
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u2x2 (d18795 v h) b243 b102

theorem d20502 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 8 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b64 : ¬ v 64 := u4x0 (d19383 v h) (neg2 b21) (neg2 b29) (neg2 b444)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b607 : ¬ v 607 := u2x0 (d8418 v h) b25
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b103 : ¬ v 103 := u9x0 (d17740 v h) b243 b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b86 : ¬ v 86 := u8x0 (d17679 v h) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)
  have b87 : ¬ v 87 := u12x1 (d17814 v h) b280 b279 b327 b25 b1 b243 b5 (neg2 b29) (neg2 b27) (neg2 b58) b59
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : ¬ v 14 := u13x6 (d17999 v h) (neg2 b39) b612 (neg2 b3) b123 b7 (neg2 b21) (neg2 b102) (neg2 b20) (neg2 b444) b508 b59 (neg2 b378)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  exact u6x6 (d10205 v h) b24 (neg2 b317) b576 b578 b575 (neg2 b93)

theorem d20504 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 93 ∨ ¬ v 86 ∨ v 325 ∨ v 277 ∨ v 17 ∨ ¬ v 2 ∨ v 8 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b103 : ¬ v 103 := u9x0 (d17740 v h) b243 b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d20505 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 8 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b172 : v 172 := u10x0 (d20502 v h) (neg2 b33) (neg2 b102) (neg2 b34) b8 b35 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b64 : ¬ v 64 := u4x0 (d19383 v h) (neg2 b21) (neg2 b29) (neg2 b444)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b101 : ¬ v 101 := u9x0 (d17773 v h) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : v 243 := u12x0 (d20504 v h) (neg2 b93) (neg2 b86) b325 b277 b17 (neg2 b2) b8 (neg2 b21) (neg2 b58) (neg2 b20) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b213 : v 213 := u4x0 (d18868 v h) b7 b214 b212
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b24 : v 24 := u8x1 (d10548 v h) b23 (neg2 b444) b547 (neg2 b86) (neg2 b93) b19 (neg2 b102)
  have b40 : ¬ v 40 := u3x1 (d18666 v h) (neg2 b24) (neg2 b20)
  have b614 : ¬ v 614 := u8x0 (d20487 v h) b40 b39 (neg2 b93) b508 b507 b575 b576
  have b509 : ¬ v 509 := u9x5 (d17584 v h) b614 (neg2 b3) (neg2 b33) (neg2 b102) b60 (neg2 b382) (neg2 b379) b612
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b586 : v 586 := u6x2 (d10222 v h) b40 (neg2 b317) (neg2 b95) b584 b583
  exact u3x3 h.g36.c3160 (neg2 b586) (neg2 b347) b37

theorem d20506 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 11 ∨ ¬ v 38 ∨ v 7 ∨ ¬ v 378 ∨ ¬ v 380 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b402 : v 402 := u5x4 (d9722 v h) b59 (neg2 b380) b11 b401
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b54 : v 54 := u2x1 h.g24.c2125 (neg2 b402)
  exact u3x3 (d18712 v h) (neg2 b54) (neg2 b52) (neg2 b38)

theorem d20507 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 34 ∨ v 8 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b64 : ¬ v 64 := u4x0 (d19383 v h) (neg2 b21) (neg2 b29) (neg2 b444)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b172 : v 172 := u10x0 (d20502 v h) (neg2 b33) (neg2 b102) (neg2 b34) b8 b35 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b93 : ¬ v 93 := u10x0 (d20505 v h) (neg2 b33) (neg2 b102) (neg2 b34) b8 b35 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b100 : v 100 := u9x0 (d20482 v h) (neg2 b34) b193 b178 (neg2 b2) b35 b5 (neg2 b58) b79
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b179 : v 179 := u5x1 (d18902 v h) b178 (neg2 b58) b5 b177
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b365 : ¬ v 365 := u3x1 h.g32.c2783 (neg2 b550) b24
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d20508 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 34 ∨ v 8 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b33 : ¬ v 33 := u9x0 (d20507 v h) (neg2 b102) (neg2 b34) b8 b35 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b614 : v 614 := u9x0 (d12207 v h) b373 (neg2 b378) b7 b37 b33 b612 b508 (neg2 b102)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d20509 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ v 17 ∨ v 252 ∨ v 247 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 243 ∨ v 254 ∨ v 249 ∨ v 19 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b281 : ¬ v 281 := u8x2 (d15899 v h) (neg2 b323) b19 b17 (neg2 b68) (neg2 b61) (neg2 b376) b18
  have b429 : v 429 := u17x12 (d17550 v h) b18 b19 (neg2 b323) b252 b247 (neg2 b86) (neg2 b243) b254 b249 (neg2 b68) b17 (neg2 b21) b397 (neg2 b58) (neg2 b378) (neg2 b444)
  exact u2x2 h.g25.c2235 (neg2 b429) b281

theorem d20510 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 252 ∨ v 247 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 243 ∨ v 254 ∨ v 249 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b275 : v 275 := u14x0 (d20509 v h) b17 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b19 (neg2 b21) (neg2 b58) (neg2 b444) b18
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b103 : ¬ v 103 := u11x1 (d17750 v h) b323 (neg2 b29) b17 (neg2 b444) (neg2 b21) (neg2 b68) b59 (neg2 b378) b18 (neg2 b9)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  exact u12x12 (d17753 v h) b323 b280 (neg2 b86) (neg2 b243) b277 b17 b7 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378)

theorem d20511 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 33 ∨ v 252 ∨ v 247 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 243 ∨ v 254 ∨ v 249 ∨ v 612 ∨ v 508 ∨ v 584 ∨ v 19 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b275 : v 275 := u14x0 (d20509 v h) b17 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b19 (neg2 b21) (neg2 b58) (neg2 b444) b18
  have b550 : ¬ v 550 := u8x0 (d19941 v h) (neg2 b275) b33 (neg2 b58) b584 (neg2 b21) b612 b508
  exact u5x5 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548 b550

theorem d20512 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 8 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b64 : ¬ v 64 := u4x0 (d19383 v h) (neg2 b21) (neg2 b29) (neg2 b444)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b102 : ¬ v 102 := u8x0 (d20508 v h) (neg2 b34) b8 b35 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b33 : ¬ v 33 := u14x0 (d20510 v h) b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 (neg2 b34) (neg2 b2) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b17 : v 17 := u17x0 (d20511 v h) b33 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b612 b508 b584 b19 (neg2 b21) (neg2 b58) (neg2 b444) b18
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b281 : ¬ v 281 := u8x0 (d15771 v h) b576 b548 b578 b550 (neg2 b68) (neg2 b376) b18
  have b417 : ¬ v 417 := u2x0 h.g25.c2202 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  exact u12x12 (d17560 v h) b18 b578 b550 b417 (neg2 b68) (neg2 b17) (neg2 b21) b429 (neg2 b379) (neg2 b376) (neg2 b378) (neg2 b444)

theorem d20513 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 252 ∨ v 247 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 243 ∨ v 254 ∨ v 249 ∨ v 19 ∨ v 7 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 444 ∨ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b275 : v 275 := u14x0 (d20509 v h) b17 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b19 (neg2 b21) (neg2 b58) (neg2 b444) b18
  have b323 : ¬ v 323 := u6x4 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b68)
  have b550 : v 550 := u5x4 (d10477 v h) (neg2 b275) b17 (neg2 b86) b548
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b329 : ¬ v 329 := u3x1 h.g32.c2778 (neg2 b550) b18
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b281 : ¬ v 281 := u10x1 (d19813 v h) (neg2 b44) b10 (neg2 b33) (neg2 b20) b414 (neg2 b444) b60 (neg2 b68) b18
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d20514 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b34 : ¬ v 34 := u7x0 (d20512 v h) b8 b35 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b102 : ¬ v 102 := u10x0 (d14012 v h) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b33 : ¬ v 33 := u15x0 (d20513 v h) b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b19 b7 (neg2 b21) (neg2 b58) (neg2 b444) b18 b10
  have b17 : v 17 := u17x0 (d20511 v h) b33 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b612 b508 b584 b19 (neg2 b21) (neg2 b58) (neg2 b444) b18
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d10219 v h) b37 (neg2 b299) b586 (neg2 b95) b584 b583

theorem d20515 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 33 ∨ v 508 ∨ v 37 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b374 : v 374 := u3x2 (d9261 v h) (neg2 b58) b375
  have b275 : ¬ v 275 := u3x1 h.g29.c2561 (neg2 b509) b33
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d20516 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b8 : v 8 := u6x0 (d20514 v h) b35 (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b69 : ¬ v 69 := u4x3 (d19714 v h) b33 b18 (neg2 b20)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b614 : ¬ v 614 := u5x0 (d20515 v h) b33 b508 b37 (neg2 b58)
  have b102 : ¬ v 102 := u9x8 (d12207 v h) b614 b373 (neg2 b378) b7 b37 b33 b612 b508
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u17x17 (d20511 v h) b17 b33 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b612 b508 b584 b19 (neg2 b21) (neg2 b58) (neg2 b444) b18

theorem d20517 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b21 : v 21 := u5x0 (d20499 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b65 : ¬ v 65 := u4x0 (d17722 v h) (neg2 b29) (neg2 b444) (neg2 b21)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b508 : ¬ v 508 := u8x0 (d20500 v h) b584 b7 b5 (neg2 b58) (neg2 b3) (neg2 b61) (neg2 b6)
  have b35 : v 35 := u5x0 (d20516 v h) (neg2 b29) (neg2 b3) (neg2 b6) (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b275 : v 275 := u6x0 (d20490 v h) b7 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b323 : ¬ v 323 := u4x2 (d16199 v h) b33 (neg2 b275) b508
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u3x3 (d18669 v h) (neg2 b43) (neg2 b44) (neg2 b35)

theorem d20518 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 102 ∨ v 8 ∨ v 35 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  exact u3x3 (d18653 v h) (neg2 b34) (neg2 b7) (neg2 b2)

theorem d20519 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b263 : ¬ v 263 := u2x0 h.g14.c1244 b95
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b88 : ¬ v 88 := u10x1 (d11219 v h) b37 b351 b303 b508 (neg2 b102) b301 b349 b507 (neg2 b61)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b81 : v 81 := u8x0 (d19632 v h) b88 b263 (neg2 b27) b10 b29 b253 (neg2 b6)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b87 : ¬ v 87 := u10x1 (d17958 v h) (neg2 b81) b352 b304 b37 b303 b351 b29 b508 b507
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d20520 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b7 : ¬ v 7 := u7x0 (d20518 v h) (neg2 b102) b8 b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b86 : v 86 := u10x0 (d20519 v h) (neg2 b5) (neg2 b34) (neg2 b102) (neg2 b33) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b93 : ¬ v 93 := u9x0 (d20479 v h) (neg2 b86) (neg2 b2) b612 b8 b21 (neg2 b58) (neg2 b6) (neg2 b9)
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  exact u7x7 (d19633 v h) (neg2 b5) b8 (neg2 b6) b217 b101 b7 b212

theorem d20521 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b5 : ¬ v 5 := u9x0 (d20520 v h) (neg2 b34) (neg2 b102) (neg2 b33) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b86 : ¬ v 86 := u10x1 (d20481 v h) (neg2 b102) (neg2 b2) b35 b8 b21 b5 (neg2 b58) (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  exact u5x5 (d18902 v h) b178 b179 (neg2 b58) b5 b177

theorem d20522 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 5 ∨ ¬ v 37 ∨ v 7 ∨ ¬ v 33 ∨ v 35 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b13 : ¬ v 13 := u4x1 h.g1.c108 (neg2 b9) (neg2 b37) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b212 : v 212 := u5x4 (d18869 v h) b213 b7 (neg2 b58) b214
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d20523 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 33 ∨ v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u8x0 (d20521 v h) (neg2 b102) (neg2 b33) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  have b12 : v 12 := u10x1 (d17840 v h) b34 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b93 : ¬ v 93 := u9x0 (d20479 v h) (neg2 b86) (neg2 b2) b612 b8 b21 (neg2 b58) (neg2 b6) (neg2 b9)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  exact u5x5 (d18904 v h) b193 b35 b194 b192 b79

theorem d20524 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 33 ∨ v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b7 : ¬ v 7 := u7x0 (d20518 v h) (neg2 b102) b8 b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u8x0 (d20521 v h) (neg2 b102) (neg2 b33) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b86 : ¬ v 86 := u8x0 (d20523 v h) (neg2 b102) (neg2 b33) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b5 : ¬ v 5 := u9x1 (d20522 v h) b86 (neg2 b37) b7 (neg2 b33) b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b13 : ¬ v 13 := u4x1 h.g1.c108 (neg2 b9) (neg2 b37) (neg2 b39)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  exact u5x5 (d18902 v h) b178 b179 (neg2 b58) b5 b177

theorem d20525 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b102 : ¬ v 102 := u7x0 (d20524 v h) (neg2 b33) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b263 : ¬ v 263 := u2x0 h.g14.c1246 b31
  have b81 : v 81 := u5x1 (d18793 v h) b264 b263 b262 b29
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b313 : ¬ v 313 := u3x0 h.g18.c1581 (neg2 b81) b39
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b5 : v 5 := u15x11 (d20483 v h) (neg2 b34) (neg2 b95) b193 b178 b301 b349 (neg2 b86) (neg2 b2) b35 b508 b21 (neg2 b58) b79 (neg2 b9)
  have b101 : ¬ v 101 := u7x6 (d18740 v h) (neg2 b87) b313 b31 b583 b361 (neg2 b95)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d20526 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 8 ∨ v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b33 : ¬ v 33 := u6x0 (d20525 v h) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b7 : ¬ v 7 := u7x0 (d20518 v h) (neg2 b102) b8 b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b193 : ¬ v 193 := u16x0 (d15165 v h) (neg2 b9) (neg2 b102) (neg2 b2) b21 b411 b575 b612 b508 (neg2 b379) b576 (neg2 b381) b60 b10 b33 b59
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b614 : v 614 := u5x2 (d10274 v h) (neg2 b275) b33 b612 (neg2 b102)
  have b17 : v 17 := u6x1 (d20489 v h) (neg2 b275) b33 (neg2 b68) b21 (neg2 b444)
  have b37 : v 37 := u5x3 (d20515 v h) (neg2 b614) b33 b508 (neg2 b58)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d20527 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 81 ∨ v 35 ∨ v 29 ∨ v 411 ∨ ¬ v 444 ∨ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b263 : v 263 := u5x2 (d18793 v h) b264 b81 b262 b29
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b31 : v 31 := u2x1 h.g14.c1246 (neg2 b263)
  exact u4x4 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27) (neg2 b31)

theorem d20528 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b69 : ¬ v 69 := u8x7 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b507 b18
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b33 : ¬ v 33 := u6x0 (d20525 v h) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b2 : v 2 := u7x0 (d15182 v h) b508 (neg2 b379) b60 b10 b33 b373
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b102 : v 102 := u9x0 (d20527 v h) b81 b35 b29 b411 (neg2 b444) b18 (neg2 b6) b10
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b193 : ¬ v 193 := u16x0 (d15165 v h) (neg2 b9) (neg2 b102) (neg2 b2) b21 b411 b575 b612 b508 (neg2 b379) b576 (neg2 b381) b60 b10 b33 b59
  have b8 : v 8 := u7x1 (d20526 v h) (neg2 b102) b35 b21 (neg2 b3) (neg2 b6) (neg2 b9)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b275 : ¬ v 275 := u6x0 (d20489 v h) b17 b33 (neg2 b68) b21 (neg2 b444)
  have b12 : ¬ v 12 := u3x0 (d18668 v h) (neg2 b8) (neg2 b38)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b34 : v 34 := u10x0 (d17840 v h) b12 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b7 : v 7 := u7x3 (d20506 v h) b275 b11 (neg2 b38) (neg2 b378) (neg2 b380) b59
  exact u3x3 (d18653 v h) (neg2 b34) (neg2 b7) (neg2 b2)

theorem d20529 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 608 ∨ v 552 ∨ v 580 ∨ v 33 ∨ v 29 ∨ v 507 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b509 : ¬ v 509 := u3x0 h.g29.c2561 (neg2 b275) b33
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  have b554 : ¬ v 554 := u3x0 h.g32.c2822 (neg2 b347) b29
  have b610 : ¬ v 610 := u3x0 h.g38.c3416 (neg2 b347) b29
  exact u8x8 (d17523 v h) (neg2 b275) b608 b552 b580 b610 b554 b582 b25

theorem d20530 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 29 ∨ ¬ v 58 ∨ ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b551 : ¬ v 551 := u2x0 (d8419 v h) b25
  have b579 : ¬ v 579 := u2x0 (d8417 v h) b25
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b275 : ¬ v 275 := u8x0 (d20529 v h) b608 b552 b580 b33 b29 b507 b25
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b582 : ¬ v 582 := u3x0 h.g35.c3115 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b509 : v 509 := u4x2 (d10463 v h) (neg2 b323) b33 b508
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b94 : ¬ v 94 := u6x4 (d10214 v h) (neg2 b299) b29 b582 b579 b580
  have b87 : ¬ v 87 := u6x5 (d10158 v h) (neg2 b299) b29 b554 b552 b551
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  exact u3x3 (d19924 v h) b29 b208 b207

theorem d20532 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u6x0 (d20530 v h) b29 (neg2 b58) (neg2 b3) (neg2 b27) (neg2 b6)
  have b21 : v 21 := u5x1 (d20528 v h) b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b103 : ¬ v 103 := u9x0 (d17740 v h) b243 b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b93 : ¬ v 93 := u12x1 (d20504 v h) b243 (neg2 b86) b325 b277 b17 (neg2 b2) b8 (neg2 b21) (neg2 b58) (neg2 b20) (neg2 b9)
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b94 : ¬ v 94 := u9x0 (d17683 v h) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  exact u2x2 h.g12.c1063 (neg2 b212) b11

theorem d20534 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 1 ∨ v 194 ∨ ¬ v 2 ∨ ¬ v 33 ∨ ¬ v 21 ∨ v 35 ∨ v 29 ∨ ¬ v 58 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b103 : ¬ v 103 := u9x0 (d17740 v h) b243 b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d20535 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u6x0 (d20530 v h) b29 (neg2 b58) (neg2 b3) (neg2 b27) (neg2 b6)
  have b21 : v 21 := u5x1 (d20528 v h) b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b86 : v 86 := u13x0 (d20534 v h) b1 b194 (neg2 b2) (neg2 b33) (neg2 b21) b35 b29 (neg2 b58) b25 (neg2 b3) (neg2 b444) (neg2 b9)
  have b243 : v 243 := u7x0 (d20532 v h) (neg2 b86) (neg2 b102) (neg2 b33) (neg2 b3) (neg2 b6) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b347 : ¬ v 347 := u6x0 (d18916 v h) (neg2 b87) b29 b352 b349 b351
  have b299 : ¬ v 299 := u6x0 (d18921 v h) (neg2 b87) b301 b29 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20536 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u6x0 (d20530 v h) b29 (neg2 b58) (neg2 b3) (neg2 b27) (neg2 b6)
  have b21 : v 21 := u5x1 (d20528 v h) b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b2 : v 2 := u13x0 (d20501 v h) b8 b35 b508 b544 b37 (neg2 b58) (neg2 b3) b60 (neg2 b444) b138 (neg2 b6) b10
  have b102 : ¬ v 102 := u5x0 (d20535 v h) (neg2 b33) (neg2 b3) (neg2 b6) (neg2 b9)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b81 : v 81 := u9x1 (d20527 v h) b102 b35 b29 b411 (neg2 b444) b18 (neg2 b6) b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b97 : ¬ v 97 := u9x0 (d17752 v h) (neg2 b243) b8 (neg2 b20) (neg2 b21) b591 (neg2 b378) (neg2 b2) (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b34 : v 34 := u3x2 h.g8.c757 (neg2 b136) (neg2 b81)
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b19 : v 19 := u15x8 (d20513 v h) (neg2 b33) b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b7 (neg2 b21) (neg2 b58) (neg2 b444) b18 b10
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b313 : ¬ v 313 := u3x0 h.g18.c1581 (neg2 b81) b39
  have b361 : ¬ v 361 := u3x0 h.g22.c1953 (neg2 b81) b39
  have b101 : ¬ v 101 := u7x6 (d18740 v h) (neg2 b87) b313 b31 b583 b361 (neg2 b95)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b100 : v 100 := u9x0 (d20482 v h) (neg2 b34) b193 b178 (neg2 b2) b35 b5 (neg2 b58) b79
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  exact u14x14 (d17746 v h) b327 (neg2 b86) b328 b280 b25 (neg2 b243) b1 b17 b7 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378)

theorem d20537 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b58 : v 58 := u4x0 (d20476 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b29 : ¬ v 29 := u4x0 (d20517 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b35 : ¬ v 35 := u6x0 (d20530 v h) b29 (neg2 b58) (neg2 b3) (neg2 b27) (neg2 b6)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b21 : v 21 := u5x1 (d20528 v h) b35 (neg2 b3) (neg2 b6) (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b33 : ¬ v 33 := u4x0 (d20536 v h) (neg2 b3) (neg2 b6) (neg2 b9)
  have b69 : ¬ v 69 := u4x3 (d19714 v h) b33 b18 (neg2 b20)
  have b614 : ¬ v 614 := u5x0 (d20515 v h) b33 b508 b37 (neg2 b58)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b102 : ¬ v 102 := u9x8 (d12207 v h) b614 b373 (neg2 b378) b7 b37 b33 b612 b508
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  exact u9x9 (d20527 v h) b102 b81 b35 b29 b411 (neg2 b444) b18 (neg2 b6) b10

theorem d20538 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 153 ∨ v 154 ∨ v 508 ∨ ¬ v 85 ∨ ¬ v 68 ∨ v 3 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b26 : v 26 := u8x3 (d18422 v h) b3 b154 b544 (neg2 b27) b153 (neg2 b68) (neg2 b6)
  exact u4x4 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d20539 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 21 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d20537 v h) (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b34 : v 34 := u14x11 (d20057 v h) b60 b612 b243 b327 b279 (neg2 b102) (neg2 b68) (neg2 b58) b17 b508 b3 (neg2 b444) (neg2 b9)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b2 : ¬ v 2 := u8x1 (d20478 v h) b86 b35 b21 (neg2 b29) (neg2 b58) (neg2 b6) (neg2 b9)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b8 : v 8 := u10x0 (d20538 v h) b153 b154 b508 (neg2 b85) (neg2 b68) b3 (neg2 b27) (neg2 b6) b10
  have b4 : ¬ v 4 := u3x0 (d18685 v h) (neg2 b34) (neg2 b8)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b143 : ¬ v 143 := u7x0 (d20116 v h) b4 (neg2 b29) b60 b3 (neg2 b58) (neg2 b9)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b142 : v 142 := u5x3 (d18937 v h) b2 b78 b143 b144
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  exact u4x4 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29) (neg2 b30)

theorem d20540 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 21 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b3 : ¬ v 3 := u3x0 (d20537 v h) (neg2 b6) (neg2 b9)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u5x0 (d20539 v h) b21 b35 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b8 : v 8 := u10x0 (d20538 v h) b153 b154 b508 (neg2 b85) (neg2 b68) b3 (neg2 b27) (neg2 b6) b10
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b30 : v 30 := u2x0 (d18709 v h) (neg2 b64)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b5 : ¬ v 5 := u4x0 h.g0.c72 (neg2 b11) (neg2 b27) (neg2 b30)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b24 : v 24 := u8x0 (d18012 v h) b612 b37 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b30)
  have b15 : ¬ v 15 := u4x1 h.g0.c55 (neg2 b11) (neg2 b22) (neg2 b24)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  exact u8x8 (d17998 v h) b16 b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)

theorem d20541 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b3 : ¬ v 3 := u3x0 (d20537 v h) (neg2 b6) (neg2 b9)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b34 : v 34 := u14x11 (d20057 v h) b60 b612 b243 b327 b279 (neg2 b102) (neg2 b68) (neg2 b58) b17 b508 b3 (neg2 b444) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b29 : ¬ v 29 := u5x0 (d20539 v h) b21 b35 (neg2 b6) (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b8 : v 8 := u10x0 (d20538 v h) b153 b154 b508 (neg2 b85) (neg2 b68) b3 (neg2 b27) (neg2 b6) b10
  have b4 : ¬ v 4 := u3x0 (d18685 v h) (neg2 b34) (neg2 b8)
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b11 : ¬ v 11 := u5x0 (d20540 v h) b21 b35 (neg2 b6) (neg2 b9)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b2 : v 2 := u5x0 (d18214 v h) b142 b143 b144 b69
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b213 : v 213 := u5x0 (d18869 v h) b7 (neg2 b58) b214 b212
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d20542 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b3 : ¬ v 3 := u3x0 (d20537 v h) (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b21 : v 21 := u4x0 (d20541 v h) b35 (neg2 b6) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b34 : v 34 := u14x11 (d20057 v h) b60 b612 b243 b327 b279 (neg2 b102) (neg2 b68) (neg2 b58) b17 b508 b3 (neg2 b444) (neg2 b9)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b153 : v 153 := u10x1 (d20538 v h) b8 b154 b508 (neg2 b85) (neg2 b68) b3 (neg2 b27) (neg2 b6) b10
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b34) (neg2 b39)
  have b94 : ¬ v 94 := u2x1 h.g9.c817 (neg2 b153)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b5 : ¬ v 5 := u7x0 (d19850 v h) b217 b8 b7 b94 b212 (neg2 b6)
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b2 : v 2 := u10x7 (d20316 v h) b13 (neg2 b16) b544 b5 (neg2 b101) b243 (neg2 b29) b18 (neg2 b9)
  exact u4x4 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4) (neg2 b16)

theorem d20543 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u3x0 (d20537 v h) (neg2 b6) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b23 : ¬ v 23 := u3x1 (d18674 v h) (neg2 b39) (neg2 b20)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b34 : v 34 := u14x11 (d20057 v h) b60 b612 b243 b327 b279 (neg2 b102) (neg2 b68) (neg2 b58) b17 b508 b3 (neg2 b444) (neg2 b9)
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b21 : v 21 := u4x0 (d20541 v h) b35 (neg2 b6) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b8 : v 8 := u4x0 (d20542 v h) b35 (neg2 b6) (neg2 b9)
  have b4 : ¬ v 4 := u3x0 (d18685 v h) (neg2 b34) (neg2 b8)
  have b12 : ¬ v 12 := u4x1 h.g2.c188 (neg2 b8) (neg2 b20) (neg2 b22)
  have b92 : ¬ v 92 := u6x0 (d20094 v h) b4 b60 b572 b3 (neg2 b58)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b29 : ¬ v 29 := u6x3 (d19389 v h) (neg2 b21) (neg2 b544) b148 b149 b18
  have b2 : v 2 := u5x0 (d18214 v h) b142 b143 b144 b69
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u5x5 (d18869 v h) b213 b7 (neg2 b58) b214 b212

theorem d20544 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b3 : ¬ v 3 := u3x0 (d20537 v h) (neg2 b6) (neg2 b9)
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b35 : v 35 := u3x0 (d20543 v h) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b28 : ¬ v 28 := u3x0 (d18725 v h) (neg2 b35) (neg2 b27)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : v 173 := u2x1 (d18831 v h) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b21 : v 21 := u3x2 h.g26.c2304 (neg2 b444) (neg2 b63)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b275 : v 275 := u6x0 (d20490 v h) b7 (neg2 b35) b5 (neg2 b58) (neg2 b61)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b418 : v 418 := u4x2 (d9728 v h) b60 b3 b417
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : v 329 := u2x1 h.g25.c2205 (neg2 b418)
  have b582 : ¬ v 582 := u3x0 h.g35.c3120 (neg2 b353) b30
  have b610 : ¬ v 610 := u3x0 h.g38.c3417 (neg2 b353) b30
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b25 : v 25 := u7x5 (d19578 v h) b610 (neg2 b275) b207 b580 b582 b608
  have b17 : v 17 := u5x1 (d10482 v h) (neg2 b275) b576 b578 (neg2 b93)
  exact u4x4 (d19364 v h) (neg2 b63) (neg2 b25) (neg2 b17) (neg2 b444)

theorem d20545 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 26 ∨ v 34 ∨ v 157 ∨ v 152 ∨ ¬ v 35 ∨ v 78 ∨ ¬ v 27 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  exact u9x9 (d19603 v h) b26 b78 b157 b159 b154 (neg2 b27) b34 (neg2 b35) b152

theorem d20546 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u3x0 (d20303 v h) (neg2 b6) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b444 : v 444 := u3x0 (d20475 v h) (neg2 b6) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b3 : ¬ v 3 := u3x0 (d20537 v h) (neg2 b6) (neg2 b9)
  have b68 : v 68 := u4x0 (d20066 v h) b3 (neg2 b444) b70
  have b78 : ¬ v 78 := u4x2 (d9037 v h) b3 b138 (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b35 : v 35 := u3x0 (d20543 v h) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u3x1 (d18657 v h) (neg2 b35) (neg2 b6)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b63 : ¬ v 63 := u3x0 (d20544 v h) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b4 : v 4 := u8x0 (d19582 v h) (neg2 b85) b8 b544 b63 b10 b60 b507
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b243 : v 243 := u9x0 (d20545 v h) b26 b34 b157 b152 (neg2 b35) b78 (neg2 b27) b10
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b159 : v 159 := u5x4 (d18849 v h) b78 b157 b158 b34
  have b154 : v 154 := u10x2 (d20538 v h) b8 b153 b508 (neg2 b85) (neg2 b68) b3 (neg2 b27) (neg2 b6) b10
  have b40 : v 40 := u2x1 h.g9.c835 (neg2 b159)
  have b32 : v 32 := u2x1 h.g9.c821 (neg2 b154)
  exact u4x4 h.g5.c438 (neg2 b27) (neg2 b32) (neg2 b35) (neg2 b40)

theorem d20547 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 34 ∨ ¬ v 16 ∨ v 222 ∨ ¬ v 85 ∨ v 212 ∨ ¬ v 2 ∨ v 60 ∨ v 411 ∨ v 444 ∨ v 544 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b4 : ¬ v 4 := u4x2 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b16)
  have b18 : v 18 := u8x2 (d14573 v h) b4 b411 b544 b444 (neg2 b85) b6 b60
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  exact u7x7 (d19083 v h) b7 b94 (neg2 b18) b20 (neg2 b2) b212 b222

theorem d20548 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 5 ∨ ¬ v 94 ∨ ¬ v 22 ∨ ¬ v 34 ∨ v 576 ∨ ¬ v 16 ∨ v 124 ∨ v 334 ∨ v 286 ∨ v 154 ∨ v 26 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 69 ∨ v 58 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b540 : ¬ v 540 := u2x0 (d18692 v h) b7
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b34)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b33 : v 33 := u5x1 (d18974 v h) b122 b124 b58 b123
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b90 : ¬ v 90 := u5x0 (d7036 v h) (neg2 b33) (neg2 b34) (neg2 b69) (neg2 b137)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b152 : v 152 := u9x4 (d19604 v h) b90 b4 b154 (neg2 b94) b286 (neg2 b85) b334 b26
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b19 : ¬ v 19 := u4x0 h.g3.c324 (neg2 b22) (neg2 b27) (neg2 b30)
  have b374 : v 374 := u5x2 (d10304 v h) b5 (neg2 b377) b375 b373
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d20549 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 576 ∨ ¬ v 16 ∨ v 124 ∨ v 58 ∨ v 544 ∨ ¬ v 29 ∨ v 61 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b94 : v 94 := u12x0 (d20547 v h) (neg2 b34) (neg2 b16) b222 (neg2 b85) b212 (neg2 b2) b60 b411 b444 b544 b6
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b18 : ¬ v 18 := u17x0 (d20548 v h) b5 (neg2 b94) (neg2 b22) (neg2 b34) b576 (neg2 b16) b124 b334 b286 b154 b26 (neg2 b137) (neg2 b2) (neg2 b69) b58 b61
  have b33 : v 33 := u6x5 (d19506 v h) b6 (neg2 b27) (neg2 b69) b10 b18
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  exact u4x4 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33) (neg2 b34)

theorem d20550 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 382 ∨ ¬ v 33 ∨ v 15 ∨ v 27 ∨ v 576 ∨ v 340 ∨ v 194 ∨ v 189 ∨ ¬ v 85 ∨ v 292 ∨ ¬ v 93 ∨ v 86 ∨ v 17 ∨ v 444 ∨ v 35 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b79 : ¬ v 79 := u7x0 (d18764 v h) (neg2 b93) b19 b340 b292 b6 (neg2 b85)
  have b409 : ¬ v 409 := u2x0 h.g24.c2142 b275
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b25 : ¬ v 25 := u8x0 (d19103 v h) b35 b189 (neg2 b33) b194 b27 b86 b79
  have b59 : v 59 := u5x0 (d9726 v h) (neg2 b382) b409 b410 b15
  exact u2x2 (d18659 v h) (neg2 b59) b25

theorem d20551 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 7 ∨ v 4 ∨ v 15 ∨ ¬ v 18 ∨ v 27 ∨ v 8 ∨ v 34 ∨ v 179 ∨ v 576 ∨ ¬ v 69 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b19 : v 19 := u17x0 (d20550 v h) (neg2 b382) (neg2 b33) b15 b27 b576 b340 b194 b189 (neg2 b85) b292 (neg2 b93) b86 b17 b444 b35 b6
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  have b25 : ¬ v 25 := u14x2 (d20273 v h) (neg2 b329) (neg2 b85) (neg2 b33) b34 b543 b26 b4 b544 b608 b612 b607 b208 b207
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u7x7 (d18199 v h) (neg2 b79) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)

theorem d20552 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 27 ∨ v 8 ∨ ¬ v 24 ∨ v 34 ∨ v 179 ∨ v 576 ∨ ¬ v 69 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b20 : ¬ v 20 := u6x3 (d19450 v h) (neg2 b24) (neg2 b2) b212 b213 (neg2 b18)
  have b7 : v 7 := u7x0 (d19083 v h) b94 (neg2 b18) b20 (neg2 b2) b212 b222
  have b33 : ¬ v 33 := u15x0 (d20551 v h) (neg2 b7) b4 b15 (neg2 b18) b27 b8 b34 b179 b576 (neg2 b69) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u7x0 (d18199 v h) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b5 : v 5 := u7x3 (d18188 v h) b79 b179 b27 b208 (neg2 b69) (neg2 b9)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b66 : ¬ v 66 := u4x0 (d20247 v h) (neg2 b39) (neg2 b508) (neg2 b31)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u5x5 (d10308 v h) b15 (neg2 b382) b374 b375 b373

theorem d20553 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 7 ∨ v 90 ∨ v 333 ∨ v 18 ∨ v 8 ∨ v 334 ∨ v 60 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b331 : ¬ v 331 := u3x0 h.g19.c1725 (neg2 b79) b18
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  exact u5x5 (d18817 v h) b90 (neg2 b329) b333 b334 b331

theorem d20554 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 8 ∨ ¬ v 24 ∨ v 34 ∨ v 184 ∨ v 179 ∨ v 576 ∨ ¬ v 69 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b18 : ¬ v 18 := u12x0 (d20552 v h) b27 b8 (neg2 b24) b34 b179 b576 (neg2 b69) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u4x1 (d18868 v h) b213 b214 b212
  have b79 : ¬ v 79 := u9x0 (d20553 v h) (neg2 b7) b90 b333 b18 b8 b334 b60 (neg2 b9)
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b33 : ¬ v 33 := u4x2 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b23 : ¬ v 23 := u4x2 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b24)
  have b66 : ¬ v 66 := u4x0 (d20247 v h) (neg2 b39) (neg2 b508) (neg2 b31)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b578 : v 578 := u9x1 (d20429 v h) (neg2 b93) b23 b60 b411 b575 b576 b444 b18
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b374 : v 374 := u5x2 (d10308 v h) b15 (neg2 b382) b375 b373
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  exact u2x2 h.g23.c2056 (neg2 b374) b275

theorem d20555 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 7 ∨ ¬ v 33 ∨ v 4 ∨ v 8 ∨ v 34 ∨ v 26 ∨ v 208 ∨ ¬ v 69 ∨ v 207 ∨ v 543 ∨ v 544 ∨ v 608 ∨ v 612 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b329 : v 329 := u6x0 (d20274 v h) (neg2 b79) (neg2 b7) b8 b60 (neg2 b9)
  have b25 : ¬ v 25 := u14x2 (d20273 v h) (neg2 b329) (neg2 b85) (neg2 b33) b34 b543 b26 b4 b544 b608 b612 b607 b208 b207
  have b59 : ¬ v 59 := u2x0 (d18659 v h) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  exact u7x7 (d18199 v h) (neg2 b79) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)

theorem d20556 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 33 ∨ v 184 ∨ v 194 ∨ v 192 ∨ v 182 ∨ ¬ v 3 ∨ v 35 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d20557 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 18 ∨ v 8 ∨ v 21 ∨ v 58 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b34 : ¬ v 34 := u10x0 (d20549 v h) b576 (neg2 b16) b124 b58 b544 (neg2 b29) b61 (neg2 b3) (neg2 b9)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b27 : v 27 := u12x0 (d20554 v h) b8 (neg2 b24) b34 b184 b179 b576 (neg2 b69) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b79 : v 79 := u9x0 (d20556 v h) (neg2 b33) b184 b194 b192 b182 (neg2 b3) b35 b6
  have b19 : v 19 := u7x2 (d18764 v h) (neg2 b79) (neg2 b93) b340 b292 b6 (neg2 b85)
  have b7 : ¬ v 7 := u15x1 (d20555 v h) (neg2 b79) (neg2 b33) b4 b8 b34 b26 b208 (neg2 b69) b207 b543 b544 b608 b612 (neg2 b9)
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  have b213 : v 213 := u4x0 (d18868 v h) b7 b214 b212
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b112 : v 112 := u5x0 (d18880 v h) b114 b113 b58 b17
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b78 : ¬ v 78 := u7x1 (d19601 v h) b26 (neg2 b101) b333 b285 b4 (neg2 b85)
  have b30 : ¬ v 30 := u4x3 h.g3.c324 (neg2 b19) (neg2 b22) (neg2 b27)
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  exact u2x2 h.g9.c815 (neg2 b152) b30

theorem d20558 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 ∨ v 179 ∨ v 576 ∨ ¬ v 102 ∨ v 208 ∨ ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 69 ∨ v 58 ∨ v 207 ∨ ¬ v 508 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b122 : v 122 := u5x0 (d18974 v h) b33 b124 b58 b123
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u7x0 (d18199 v h) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b178 : v 178 := u5x0 (d18901 v h) b179 b5 b177 b79
  have b22 : ¬ v 22 := u11x0 (d15135 v h) b373 (neg2 b377) (neg2 b38) b5 b612 (neg2 b102) b444 b576 b33 (neg2 b69)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b112 : ¬ v 112 := u2x0 h.g7.c663 b22
  have b7 : ¬ v 7 := u3x0 (d18679 v h) (neg2 b13) (neg2 b39)
  have b114 : v 114 := u5x1 (d18880 v h) b112 b113 b58 b17
  have b98 : ¬ v 98 := u4x0 (d18966 v h) b7 b208 b207
  exact u2x2 h.g7.c667 (neg2 b114) b98

theorem d20559 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 21 ∨ v 58 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b34 : ¬ v 34 := u10x0 (d20549 v h) b576 (neg2 b16) b124 b58 b544 (neg2 b29) b61 (neg2 b3) (neg2 b9)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b27 : v 27 := u12x0 (d20554 v h) b8 (neg2 b24) b34 b184 b179 b576 (neg2 b69) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b33 : v 33 := u13x0 (d20558 v h) b5 b179 b576 (neg2 b102) b208 (neg2 b137) (neg2 b2) (neg2 b69) b58 b207 (neg2 b508) b35
  have b79 : v 79 := u9x0 (d20556 v h) (neg2 b33) b184 b194 b192 b182 (neg2 b3) b35 b6
  have b18 : ¬ v 18 := u9x1 (d20557 v h) (neg2 b33) b8 b21 b58 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2404 (neg2 b79)
  have b331 : ¬ v 331 := u3x0 h.g19.c1725 (neg2 b79) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b90 : ¬ v 90 := u4x0 (d9413 v h) (neg2 b4) (neg2 b69) (neg2 b137)
  have b7 : ¬ v 7 := u9x1 (d20553 v h) (neg2 b79) b90 b333 b18 b8 b334 b60 (neg2 b9)
  have b329 : ¬ v 329 := u5x1 (d18817 v h) b90 b333 b334 b331
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u13x13 (d12995 v h) b414 b443 b544 (neg2 b4) b373 b6 b543 (neg2 b378) b7 b444 (neg2 b137) b18 (neg2 b69)

theorem d20560 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 58 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b8 : v 8 := u7x0 (d20559 v h) b21 b58 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  exact u13x13 (d20558 v h) b33 b5 b179 b576 (neg2 b102) b208 (neg2 b137) (neg2 b2) (neg2 b69) b58 b207 (neg2 b508) b35

theorem d20561 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b21 : v 21 := u6x0 (d20560 v h) b58 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b78 : v 78 := u8x1 (d19130 v h) (neg2 b21) b148 b26 b153 b99 (neg2 b29) b18
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  exact u8x8 (d18746 v h) (neg2 b78) b340 b444 b19 b292 (neg2 b85) (neg2 b93) b6

theorem d20562 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 323 ∨ ¬ v 34 ∨ ¬ v 16 ∨ v 184 ∨ ¬ v 102 ∨ v 292 ∨ ¬ v 68 ∨ ¬ v 137 ∨ ¬ v 18 ∨ v 576 ∨ ¬ v 382 ∨ v 587 ∨ v 575 ∨ v 61 ∨ v 612 ∨ ¬ v 3 ∨ v 35 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b450 : ¬ v 450 := u2x0 h.g26.c2332 (neg2 b323)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b449 : v 449 := u4x1 (d9742 v h) b61 b450 b17
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b41 : v 41 := u2x1 h.g26.c2330 (neg2 b449)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b23 : v 23 := u3x2 h.g26.c2314 (neg2 b445) (neg2 b311)
  have b44 : ¬ v 44 := u3x1 (d18681 v h) (neg2 b41) (neg2 b33)
  have b42 : ¬ v 42 := u4x3 h.g6.c505 (neg2 b33) (neg2 b34) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b41)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b24 : ¬ v 24 := u4x3 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b23)
  have b588 : ¬ v 588 := u2x0 (d18701 v h) b44
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  exact u9x9 (d18985 v h) b48 (neg2 b365) (neg2 b382) b588 (neg2 b287) b24 b292 b89 b587

theorem d20563 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 184 ∨ v 2 ∨ ¬ v 18 ∨ v 576 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b33 : ¬ v 33 := u19x0 (d20562 v h) (neg2 b323) (neg2 b34) (neg2 b16) b184 (neg2 b102) b292 (neg2 b68) (neg2 b137) (neg2 b18) b576 (neg2 b382) b587 b575 b61 b612 (neg2 b3) b35 b6
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b17 : v 17 := u4x0 (d10440 v h) (neg2 b323) b445 b444
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b13 : v 13 := u14x1 (d20161 v h) (neg2 b34) (neg2 b102) (neg2 b93) (neg2 b17) b20 b59 b576 b612 (neg2 b63) b2 (neg2 b58) (neg2 b18) (neg2 b9)
  have b5 : v 5 := u3x2 h.g23.c2066 (neg2 b375) (neg2 b335)
  exact u10x10 (d20091 v h) (neg2 b13) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)

theorem d20564 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b34 : ¬ v 34 := u9x0 (d20563 v h) b184 b2 (neg2 b18) b576 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b17 : ¬ v 17 := u8x2 (d18302 v h) b95 b81 b257 b21 (neg2 b3) b252 b10
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x2 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b24)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d20565 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 5 ∨ v 1 ∨ v 4 ∨ v 17 ∨ v 20 ∨ v 7 ∨ v 60 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 61 ∨ ¬ v 508 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b540 : ¬ v 540 := u2x0 h.g31.c2678 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b27 : v 27 := u8x1 (d18494 v h) (neg2 b58) b20 (neg2 b69) b444 b5 (neg2 b18) (neg2 b9)
  have b323 : ¬ v 323 := u7x0 (d12609 v h) b444 b1 b5 b17 b540 (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b394 : ¬ v 394 := u2x0 h.g23.c2101 b323
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b393 : v 393 := u4x1 (d18801 v h) b394 (neg2 b378) b7
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b44 : v 44 := u2x1 h.g23.c2100 (neg2 b393)
  exact u7x7 (d20012 v h) (neg2 b44) b335 b390 (neg2 b508) b5 b61 b17

theorem d20567 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 93 ∨ ¬ v 86 ∨ v 79 ∨ v 17 ∨ v 194 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 444 ∨ v 35 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b23 : v 23 := u9x0 (d18246 v h) b17 b22 (neg2 b86) (neg2 b93) b20 (neg2 b58) b443 b444
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b39 : ¬ v 39 := u4x3 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b34)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d20568 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 100 ∨ v 79 ∨ v 17 ∨ v 194 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 576 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 29 ∨ v 608 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b11 : ¬ v 11 := u13x0 (d20567 v h) (neg2 b93) (neg2 b86) b79 b17 b194 (neg2 b34) (neg2 b2) (neg2 b18) (neg2 b58) b444 b35 b443
  have b213 : v 213 := u16x6 (d18057 v h) b11 b79 b608 b7 b20 b179 (neg2 b101) b27 (neg2 b29) (neg2 b93) b5 b444 (neg2 b58) b443 (neg2 b9)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  exact u10x10 (d18055 v h) b23 b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443

theorem d20569 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 27 ∨ v 60 ∨ ¬ v 379 ∨ ¬ v 377 ∨ ¬ v 29 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d20570 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ v 79 ∨ v 17 ∨ v 194 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 576 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 29 ∨ v 608 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : v 27 := u15x0 (d20568 v h) b100 b79 b17 b194 (neg2 b34) (neg2 b2) (neg2 b18) b576 (neg2 b58) b444 (neg2 b29) b608 b35 (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b101 : ¬ v 101 := u6x4 (d10269 v h) (neg2 b281) b26 b610 b608 b607
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  exact u9x9 (d20482 v h) b100 (neg2 b34) b193 b178 (neg2 b2) b35 b5 (neg2 b58) b79

theorem d20571 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 194 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b17 : ¬ v 17 := u4x0 h.g4.c337 (neg2 b18) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b69 : ¬ v 69 := u13x0 (d20565 v h) b5 b1 b4 b17 b20 b7 b60 (neg2 b18) (neg2 b58) b61 (neg2 b508) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b100 : v 100 := u15x0 (d20570 v h) b79 b17 b194 (neg2 b34) (neg2 b2) (neg2 b18) b576 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 b35 (neg2 b9)
  have b173 : ¬ v 173 := u3x0 (d9050 v h) b20 (neg2 b100)
  have b208 : v 208 := u4x1 (d18798 v h) (neg2 b100) b20 b207
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b22 : ¬ v 22 := u4x1 h.g4.c347 (neg2 b18) (neg2 b34) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  have b358 : ¬ v 358 := u3x0 h.g21.c1927 (neg2 b100) b22
  have b310 : ¬ v 310 := u3x0 h.g17.c1555 (neg2 b100) b22
  exact u9x9 (d18424 v h) b12 b310 b358 b30 (neg2 b78) b548 (neg2 b86) (neg2 b94) b547

theorem d20572 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 328 ∨ v 280 ∨ v 194 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 576 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 29 ∨ v 608 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b79 : ¬ v 79 := u7x0 (d18199 v h) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)
  exact u15x15 (d20570 v h) b100 b79 b17 b194 (neg2 b34) (neg2 b2) (neg2 b18) b576 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 b35 (neg2 b9)

theorem d20573 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 68 ∨ v 59 ∨ v 33 ∨ v 194 ∨ v 584 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 576 ∨ v 21 ∨ ¬ v 58 ∨ ¬ v 29 ∨ v 61 ∨ v 608 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b100 : v 100 := u15x0 (d20570 v h) b79 b17 b194 (neg2 b34) (neg2 b2) (neg2 b18) b576 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 b35 (neg2 b9)
  have b208 : v 208 := u4x1 (d18798 v h) (neg2 b100) b20 b207
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b458 : v 458 := u4x1 (d18769 v h) b457 b20 (neg2 b378)
  have b52 : ¬ v 52 := u7x0 (d19958 v h) b465 (neg2 b18) (neg2 b34) b61 (neg2 b380) (neg2 b38)
  exact u2x2 h.g27.c2355 (neg2 b458) b52

theorem d20574 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 93 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  have b86 : ¬ v 86 := u9x3 (d17882 v h) b19 (neg2 b93) b35 (neg2 b102) b289 b337 b444 b443
  have b88 : ¬ v 88 := u9x0 (d18751 v h) b35 b443 b444 (neg2 b102) b339 b291 b289 b337
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b173 : v 173 := u2x1 (d18831 v h) b172
  exact u15x15 (d18305 v h) b35 b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) b252 (neg2 b102) b289 b337 b443 b444 b10

theorem d20575 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 79 ∨ v 179 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 20 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b19 : v 19 := u10x0 (d20574 v h) (neg2 b93) (neg2 b79) (neg2 b17) (neg2 b102) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b86 : ¬ v 86 := u14x1 (d18556 v h) (neg2 b93) (neg2 b2) (neg2 b58) b547 b575 (neg2 b79) b179 (neg2 b101) (neg2 b29) b576 b5 (neg2 b18) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b27 : v 27 := u10x5 (d18055 v h) b23 b31 b608 b576 (neg2 b101) (neg2 b93) b444 (neg2 b58) b443
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  exact u3x3 h.g38.c3413 (neg2 b610) (neg2 b329) b26

theorem d20576 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 100 ∨ ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b33 : ¬ v 33 := u9x0 (d20571 v h) b194 (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b69 : ¬ v 69 := u15x0 (d20572 v h) b328 b280 b194 (neg2 b34) (neg2 b2) (neg2 b18) b576 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b17 : v 17 := u17x0 (d20573 v h) (neg2 b68) b59 b33 b194 b584 (neg2 b34) (neg2 b2) (neg2 b18) b576 b21 (neg2 b58) (neg2 b29) b61 b608 b35 (neg2 b9)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u12x0 (d20575 v h) (neg2 b79) b179 (neg2 b17) (neg2 b102) b20 (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b19 : v 19 := u9x2 (d18265 v h) b35 (neg2 b95) (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b305 : ¬ v 305 := u5x0 (d18924 v h) b310 b38 b307 (neg2 b95)
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d20577 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 339 ∨ v 291 ∨ v 27 ∨ v 8 ∨ ¬ v 101 ∨ v 154 ∨ ¬ v 17 ∨ v 20 ∨ v 26 ∨ v 444 ∨ ¬ v 3 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b87 : v 87 := u6x4 (d19530 v h) b94 b8 (neg2 b3) b20 (neg2 b17)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b78 : v 78 := u5x1 (d18841 v h) b26 b154 b152 b153
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  exact u9x9 (d18757 v h) (neg2 b87) b339 b289 b444 b291 b27 b337 (neg2 b101) b443

theorem d20578 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 93 ∨ v 154 ∨ ¬ v 17 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 607 ∨ v 444 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b173 : ¬ v 173 := u13x0 (d20577 v h) b339 b291 b27 b8 (neg2 b101) b154 (neg2 b17) b20 b26 b444 (neg2 b3) b6
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  exact u3x3 h.g38.c3413 (neg2 b610) (neg2 b329) b26

theorem d20579 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 5 ∨ ¬ v 101 ∨ v 223 ∨ v 79 ∨ v 100 ∨ ¬ v 17 ∨ v 340 ∨ v 292 ∨ v 20 ∨ v 26 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b19 : v 19 := u13x1 (d18357 v h) b100 b292 b340 b27 b189 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  exact u2x2 h.g25.c2217 (neg2 b422) (neg2 b335)

theorem d20580 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 79 ∨ v 154 ∨ v 100 ∨ ¬ v 17 ∨ v 340 ∨ v 292 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b5 : ¬ v 5 := u13x0 (d20578 v h) (neg2 b93) b154 (neg2 b17) b20 (neg2 b2) (neg2 b18) b607 b444 (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b27 : v 27 := u18x0 (d20579 v h) b5 (neg2 b101) b223 b79 b100 (neg2 b17) b340 b292 b20 b26 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b610 : v 610 := u6x2 (d10269 v h) (neg2 b281) b26 b608 (neg2 b101) b607
  exact u3x3 h.g38.c3413 (neg2 b610) (neg2 b329) b26

theorem d20581 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b33 : ¬ v 33 := u9x0 (d20571 v h) b194 (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b69 : ¬ v 69 := u15x0 (d20572 v h) b328 b280 b194 (neg2 b34) (neg2 b2) (neg2 b18) b576 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b17 : v 17 := u17x0 (d20573 v h) (neg2 b68) b59 b33 b194 b584 (neg2 b34) (neg2 b2) (neg2 b18) b576 b21 (neg2 b58) (neg2 b29) b61 b608 b35 (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b79 : ¬ v 79 := u10x0 (d20576 v h) b100 (neg2 b102) (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b93 : ¬ v 93 := u17x0 (d20580 v h) b79 b154 b100 (neg2 b17) b340 b292 b20 (neg2 b2) (neg2 b18) (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b5 : v 5 := u9x6 (d20482 v h) b100 (neg2 b34) b193 b178 (neg2 b2) b35 (neg2 b58) b79
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

theorem d20582 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b33 : ¬ v 33 := u9x0 (d20571 v h) b194 (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b243 : v 243 := u9x0 (d20581 v h) (neg2 b102) (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b19 : v 19 := u11x7 (d18745 v h) b35 b339 b291 b444 b6 b443 (neg2 b102) b337 b289 (neg2 b86)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d20583 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b102 : ¬ v 102 := u8x0 (d20582 v h) (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b17 : ¬ v 17 := u8x3 (d20165 v h) b102 b252 b257 b81 (neg2 b3) b21 b10
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b100 : v 100 := u9x0 (d20482 v h) (neg2 b34) b193 b178 (neg2 b2) b35 b5 (neg2 b58) b79
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b604 : ¬ v 604 := u3x0 h.g38.c3359 (neg2 b63) b21
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b194 : v 194 := u9x1 (d20571 v h) (neg2 b33) (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b40 : v 40 := u2x1 h.g11.c973 (neg2 b194)
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g5.c427 (neg2 b25) (neg2 b33) (neg2 b40)
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b317 : ¬ v 317 := u5x0 (d18919 v h) b319 b321 b24 (neg2 b86)
  have b365 : ¬ v 365 := u5x0 (d18896 v h) b369 b24 b367 (neg2 b86)
  have b606 : v 606 := u5x4 (d10255 v h) b317 (neg2 b100) b604 b603
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d20584 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b102 : ¬ v 102 := u8x0 (d20582 v h) (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b17 : ¬ v 17 := u8x3 (d20165 v h) b102 b252 b257 b81 (neg2 b3) b21 b10
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : ¬ v 33 := u8x0 (d20583 v h) (neg2 b34) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b194 : v 194 := u17x4 (d20573 v h) b17 (neg2 b68) b59 b33 b584 (neg2 b34) (neg2 b2) (neg2 b18) b576 b21 (neg2 b58) (neg2 b29) b61 b608 b35 (neg2 b9)
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b40 : v 40 := u2x1 h.g11.c973 (neg2 b194)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b473 : ¬ v 473 := u2x0 h.g27.c2394 b287
  have b24 : ¬ v 24 := u4x1 h.g4.c349 (neg2 b18) (neg2 b34) (neg2 b40)
  have b458 : v 458 := u4x1 (d18769 v h) b457 b20 (neg2 b378)
  have b474 : v 474 := u5x4 (d9948 v h) b61 (neg2 b382) b24 b473
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b56 : v 56 := u2x1 h.g27.c2399 (neg2 b474)
  exact u3x3 (d18727 v h) (neg2 b56) (neg2 b52) (neg2 b40)

theorem d20585 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 17 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 63 ∨ ¬ v 378 ∨ ¬ v 58 ∨ v 373 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u10x4 (d18384 v h) b17 b21 (neg2 b63) b19 (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  exact u5x5 (d20243 v h) b20 b17 b19 (neg2 b58) b444

theorem d20586 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 102 ∨ v 34 ∨ v 60 ∨ ¬ v 58 ∨ ¬ v 377 ∨ ¬ v 29 ∨ v 612 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  exact u3x3 h.g39.c3454 (neg2 b614) (neg2 b329) b34

theorem d20588 (v : Nat → Prop) (h : Inputs v) : v 610 ∨ ¬ v 78 ∨ ¬ v 101 ∨ v 27 ∨ v 26 ∨ v 607 ∨ v 444 ∨ v 608 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : ¬ v 610 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  have b414 : v 414 := u6x3 (d4425 v h) (neg2 b78) b26 b608 b610 (neg2 b101)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : ¬ v 335 := u3x1 h.g25.c2192 (neg2 b414) b6
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d20589 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ v 15 ∨ v 59 ∨ v 17 ∨ v 27 ∨ ¬ v 382 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : v 610 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b410 : ¬ v 410 := u2x0 h.g24.c2146 (neg2 b365)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b409 : v 409 := u5x2 (d9726 v h) b59 (neg2 b382) b410 b15
  have b275 : ¬ v 275 := u3x1 h.g26.c2309 (neg2 b445) b17
  exact u2x2 h.g24.c2142 (neg2 b409) b275

theorem d20590 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ v 20 ∨ v 5 ∨ v 17 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u8x3 (d18494 v h) (neg2 b58) b27 b20 b444 b5 (neg2 b18) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b610 : ¬ v 610 := u8x0 (d20589 v h) b15 b59 b17 b27 (neg2 b382) b444 b443
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  exact u2x2 h.g25.c2217 (neg2 b422) (neg2 b335)

theorem d20591 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 94 ∨ v 79 ∨ v 59 ∨ v 17 ∨ ¬ v 33 ∨ v 27 ∨ v 26 ∨ ¬ v 58 ∨ v 444 ∨ v 608 ∨ ¬ v 3 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b610 : v 610 := u9x0 (d20588 v h) (neg2 b78) (neg2 b101) b27 b26 b607 b444 b608 b6
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b15 : v 15 := u8x1 (d20589 v h) (neg2 b610) b59 b17 b27 (neg2 b382) b444 b443
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b25 : ¬ v 25 := u4x0 h.g5.c425 (neg2 b30) (neg2 b33) (neg2 b38)
  exact u7x7 (d18425 v h) b1 b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)

theorem d20592 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 5 ∨ v 17 ∨ ¬ v 33 ∨ v 27 ∨ v 194 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b69 : ¬ v 69 := u8x3 (d18494 v h) (neg2 b58) b27 b20 b444 b5 (neg2 b18) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b100 : v 100 := u13x0 (d20590 v h) b20 b5 b17 b27 (neg2 b2) (neg2 b18) (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 (neg2 b9)
  have b173 : ¬ v 173 := u3x0 (d9050 v h) b20 (neg2 b100)
  have b208 : v 208 := u4x1 (d18798 v h) (neg2 b100) b20 b207
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b184 : v 184 := u5x1 (d18892 v h) b183 b182 b79 b6
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b101 : ¬ v 101 := u17x0 (d20591 v h) (neg2 b16) (neg2 b38) (neg2 b78) (neg2 b86) (neg2 b94) b79 b59 b17 (neg2 b33) b27 b26 (neg2 b58) b444 b608 (neg2 b3) b6
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b1 : ¬ v 1 := u3x0 (d18715 v h) (neg2 b7) (neg2 b33)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b25 : v 25 := u9x1 (d17683 v h) (neg2 b94) (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)
  have b30 : ¬ v 30 := u4x1 h.g5.c425 (neg2 b25) (neg2 b33) (neg2 b38)
  have b32 : ¬ v 32 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b25)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b189 : ¬ v 189 := u2x0 h.g11.c959 b32
  exact u5x5 (d18903 v h) b189 b187 b79 b27 b188

theorem d20593 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 20 ∨ v 17 ∨ v 8 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b59 : v 59 := u11x6 (d18349 v h) b576 (neg2 b93) (neg2 b2) b17 (neg2 b20) (neg2 b58) (neg2 b378) b5 b444 (neg2 b18)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b173 : v 173 := u2x0 (d11802 v h) (neg2 b59)
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b24 : ¬ v 24 := u12x3 (d20552 v h) (neg2 b18) b27 b8 b34 b179 b576 (neg2 b69) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  exact u5x5 (d18781 v h) (neg2 b79) b257 b259 b21 b258

theorem d20594 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b20 : v 20 := u12x0 (d20592 v h) b5 b17 (neg2 b33) b27 b194 (neg2 b2) (neg2 b18) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b93 : ¬ v 93 := u11x0 (d20593 v h) (neg2 b20) b17 b8 (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b390 : ¬ v 390 := u8x0 (d18433 v h) b17 b22 b548 (neg2 b86) b547 b443 b444
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d20595 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 5 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 607 ∨ v 444 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b154 : v 154 := u13x2 (d20578 v h) (neg2 b5) (neg2 b93) (neg2 b17) b20 (neg2 b2) (neg2 b18) b607 b444 (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  exact u2x2 h.g9.c820 (neg2 b154) (neg2 b101)

theorem d20596 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 607 ∨ v 444 ∨ ¬ v 29 ∨ v 608 ∨ v 612 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : ¬ v 93 := u12x0 (d20595 v h) (neg2 b5) b20 (neg2 b17) (neg2 b2) (neg2 b18) b607 b444 (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  exact u3x3 h.g39.c3454 (neg2 b614) (neg2 b329) b34

theorem d20597 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 33 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b17 : v 17 := u9x0 (d20594 v h) (neg2 b33) (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b20 : ¬ v 20 := u3x2 (d18721 v h) (neg2 b33) (neg2 b17)
  have b5 : ¬ v 5 := u14x0 (d20596 v h) b20 (neg2 b17) (neg2 b102) b34 (neg2 b2) (neg2 b18) b607 b444 (neg2 b29) b608 b612 (neg2 b3) (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b79 : v 79 := u18x4 (d20579 v h) b27 b5 (neg2 b101) b223 b100 (neg2 b17) b340 b292 b20 b26 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  exact u12x12 (d20575 v h) (neg2 b93) (neg2 b79) b179 (neg2 b17) (neg2 b102) b20 (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)

theorem d20598 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ v 27 ∨ v 26 ∨ v 61 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : v 610 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b335 : ¬ v 335 := u3x1 h.g38.c3414 (neg2 b610) b27
  have b329 : ¬ v 329 := u3x1 h.g38.c3413 (neg2 b610) b26
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  exact u2x2 h.g25.c2214 (neg2 b421) (neg2 b287)

theorem d20599 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 59 ∨ v 33 ∨ v 17 ∨ v 610 ∨ v 27 ∨ ¬ v 102 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 377 ∨ v 608 ∨ v 612 ∨ ¬ v 63 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b69 : ¬ v 69 := u8x3 (d18494 v h) (neg2 b58) b27 b20 b444 b5 (neg2 b18) (neg2 b9)
  have b100 : v 100 := u13x0 (d20590 v h) b20 b5 b17 b27 (neg2 b2) (neg2 b18) (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b173 : ¬ v 173 := u3x0 (d9050 v h) b20 (neg2 b100)
  have b208 : v 208 := u4x1 (d18798 v h) (neg2 b100) b20 b207
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b93 : ¬ v 93 := u3x1 h.g12.c1046 (neg2 b208) b20
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : ¬ v 101 := u9x2 (d20588 v h) b610 (neg2 b78) b27 b26 b607 b444 b608 b6
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b11 : ¬ v 11 := u3x1 (d18717 v h) (neg2 b7) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  have b39 : v 39 := u12x0 (d20203 v h) b580 b35 b13 (neg2 b102) b33 (neg2 b94) b59 b27 b612 (neg2 b58) b444
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b323 : v 323 := u7x0 (d20204 v h) (neg2 b39) (neg2 b38) b13 b11 b59 (neg2 b58)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10440 v h) b17 (neg2 b323) b445 b444

theorem d20600 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b33 : ¬ v 33 := u9x1 (d20594 v h) b17 (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b20 : v 20 := u18x0 (d20599 v h) b59 b33 b17 b610 b27 (neg2 b102) (neg2 b2) (neg2 b18) b21 (neg2 b58) b444 (neg2 b377) b608 b612 (neg2 b63) b35 (neg2 b9)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b93 : ¬ v 93 := u11x1 (d18349 v h) b576 (neg2 b2) b17 (neg2 b20) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b69 : ¬ v 69 := u2x1 (d13597 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : ¬ v 101 := u9x2 (d20588 v h) b610 (neg2 b78) b27 b26 b607 b444 b608 b6
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b213 : v 213 := u5x3 (d18735 v h) (neg2 b136) b7 b214 b212
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d20601 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 20 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u8x0 (d20600 v h) (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b93 : ¬ v 93 := u9x0 (d20597 v h) (neg2 b33) (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : ¬ v 101 := u9x2 (d20588 v h) b610 (neg2 b78) b27 b26 b607 b444 b608 b6
  exact u7x7 (d20207 v h) b101 b217 b222 b20 (neg2 b17) b8 (neg2 b3)

theorem d20602 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 20 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b17 : v 17 := u8x0 (d20600 v h) (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b5 : ¬ v 5 := u14x0 (d20596 v h) b20 (neg2 b17) (neg2 b102) b34 (neg2 b2) (neg2 b18) b607 b444 (neg2 b29) b608 b612 (neg2 b3) (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b208 : ¬ v 208 := u3x0 h.g12.c1046 (neg2 b93) b20
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b100 : ¬ v 100 := u4x0 (d18798 v h) b208 b20 b207
  have b79 : v 79 := u18x4 (d20579 v h) b27 b5 (neg2 b101) b223 b100 (neg2 b17) b340 b292 b20 b26 (neg2 b58) b444 (neg2 b377) (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  exact u12x12 (d20575 v h) (neg2 b93) (neg2 b79) b179 (neg2 b17) (neg2 b102) b20 (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)

theorem d20603 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b17 : v 17 := u8x0 (d20600 v h) (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b5 : ¬ v 5 := u14x0 (d20596 v h) b20 (neg2 b17) (neg2 b102) b34 (neg2 b2) (neg2 b18) b607 b444 (neg2 b29) b608 b612 (neg2 b3) (neg2 b9)
  have b33 : ¬ v 33 := u9x0 (d20601 v h) b20 (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b93 : ¬ v 93 := u9x0 (d20602 v h) b20 (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : ¬ v 101 := u9x2 (d20588 v h) b610 (neg2 b78) b27 b26 b607 b444 b608 b6
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b8 : v 8 := u7x5 (d20207 v h) b101 b217 b222 b20 (neg2 b17) (neg2 b3)
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b223 : v 223 := u4x1 (d18864 v h) b224 b222 b20
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b586 : ¬ v 586 := u3x0 h.g36.c3158 (neg2 b335) b35
  have b40 : ¬ v 40 := u3x2 (d18728 v h) (neg2 b16) (neg2 b8)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u6x6 (d10222 v h) b40 (neg2 b317) b586 (neg2 b95) b584 b583

theorem d20604 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b17 : v 17 := u8x0 (d20600 v h) (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b20 : v 20 := u8x0 (d20603 v h) (neg2 b102) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g25.c2192 (neg2 b414) (neg2 b335) b6

theorem d20605 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 33 ∨ v 20 ∨ v 5 ∨ ¬ v 14 ∨ ¬ v 23 ∨ v 17 ∨ ¬ v 78 ∨ ¬ v 94 ∨ v 183 ∨ v 178 ∨ ¬ v 172 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 548 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b194 : v 194 := u12x5 (d20592 v h) b20 b5 b17 (neg2 b33) b27 (neg2 b2) (neg2 b18) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b101 : ¬ v 101 := u9x2 (d20588 v h) b610 (neg2 b78) b27 b26 b607 b444 b608 b6
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b40 : v 40 := u2x1 h.g11.c973 (neg2 b194)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b7 : v 7 := u7x0 (d19084 v h) (neg2 b2) b222 b101 b212 (neg2 b18) b20
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b15 : ¬ v 15 := u3x2 (d18664 v h) (neg2 b7) (neg2 b40)
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b182 : v 182 := u5x4 (d18893 v h) (neg2 b78) b183 b184 b6
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  exact u12x12 (d18540 v h) (neg2 b12) (neg2 b14) (neg2 b29) (neg2 b23) (neg2 b11) b214 (neg2 b94) b547 b27 b548 b444 (neg2 b9)

theorem d20606 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 20 ∨ v 5 ∨ ¬ v 14 ∨ ¬ v 23 ∨ v 17 ∨ ¬ v 78 ∨ ¬ v 94 ∨ v 183 ∨ v 178 ∨ ¬ v 172 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 548 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b27 : v 27 := u19x0 (d20605 v h) (neg2 b33) b20 b5 (neg2 b14) (neg2 b23) b17 (neg2 b78) (neg2 b94) b183 b178 (neg2 b172) (neg2 b2) (neg2 b18) b548 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b582 : v 582 := u6x2 (d10213 v h) (neg2 b281) b26 b579 (neg2 b94) b580
  exact u3x3 h.g35.c3116 (neg2 b582) (neg2 b329) b26

theorem d20607 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 33 ∨ v 20 ∨ v 5 ∨ v 59 ∨ ¬ v 95 ∨ v 21 ∨ ¬ v 379 ∨ ¬ v 378 ∨ v 61 ∨ ¬ v 63 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b287 : ¬ v 287 := u9x0 (d18452 v h) b33 b35 b584 (neg2 b95) b583 (neg2 b377) b59 b5
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  have b458 : v 458 := u4x1 (d18769 v h) b457 b20 (neg2 b378)
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b52 : v 52 := u2x1 h.g27.c2355 (neg2 b458)
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d20608 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 7 ∨ v 20 ∨ ¬ v 78 ∨ ¬ v 172 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 607 ∨ v 61 ∨ v 608 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b101 : ¬ v 101 := u9x2 (d20588 v h) b610 (neg2 b78) b27 b26 b607 b444 b608 b6
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u7x7 (d19084 v h) b7 (neg2 b2) b222 b101 b212 (neg2 b18) b20

theorem d20609 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 95 ∨ v 34 ∨ v 60 ∨ ¬ v 58 ∨ v 583 ∨ ¬ v 377 ∨ ¬ v 29 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b584 : v 584 := u6x4 (d10221 v h) (neg2 b281) b34 b586 (neg2 b95) b583
  exact u2x2 h.g36.c3138 (neg2 b584) b65

theorem d20610 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b583 : ¬ v 583 := u3x0 h.g35.c3133 (neg2 b377) b35
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : v 2 := u7x0 (d20564 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b34 : ¬ v 34 := u7x0 (d20584 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b102 : ¬ v 102 := u7x0 (d20604 v h) (neg2 b18) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b173 : ¬ v 173 := u5x4 (d10492 v h) b443 b444 (neg2 b243) (neg2 b508)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b59 : ¬ v 59 := u2x1 (d11802 v h) b173
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b17 : ¬ v 17 := u8x3 (d20165 v h) b102 b252 b257 b81 (neg2 b3) b21 b10
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b19 : v 19 := u9x0 (d20585 v h) b17 (neg2 b18) b21 (neg2 b63) (neg2 b378) (neg2 b58) b373 b444
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b27 : ¬ v 27 := u11x0 (d20609 v h) (neg2 b19) (neg2 b23) (neg2 b95) b34 b60 (neg2 b58) b583 (neg2 b377) (neg2 b29) (neg2 b9)
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b101 : ¬ v 101 := u9x2 (d20588 v h) b610 (neg2 b78) b27 b26 b607 b444 b608 b6
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b7 : v 7 := u5x1 (d18735 v h) (neg2 b136) b214 b213 b212
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b33 : v 33 := u13x1 (d20607 v h) (neg2 b7) b20 b5 b59 (neg2 b95) b21 (neg2 b379) (neg2 b378) b61 (neg2 b63) b35 (neg2 b9)
  exact u18x18 (d20606 v h) (neg2 b33) b20 b5 (neg2 b14) (neg2 b23) b17 (neg2 b78) (neg2 b94) b183 b178 (neg2 b172) (neg2 b2) (neg2 b18) b548 (neg2 b508) (neg2 b3) b35 (neg2 b9)

theorem d20611 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 16 ∨ v 149 ∨ v 189 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 187 ∨ v 79 ∨ ¬ v 85 ∨ v 59 ∨ ¬ v 19 ∨ v 17 ∨ v 18 ∨ ¬ v 58 ∨ v 543 ∨ v 444 ∨ v 544 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b12 : v 12 := u10x4 (d20305 v h) b22 b544 b310 b358 b149 (neg2 b93) (neg2 b85) b543 b18
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b25 : ¬ v 25 := u4x2 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b31)
  have b610 : ¬ v 610 := u8x0 (d20589 v h) b15 b59 b17 b27 (neg2 b382) b444 b443
  have b375 : v 375 := u6x1 (d4432 v h) (neg2 b58) b608 b25 b610 (neg2 b101)
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  exact u4x4 (d10440 v h) b17 (neg2 b323) b445 b444

theorem d20612 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 194 ∨ v 20 ∨ v 17 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b19 : v 19 := u5x2 (d20243 v h) b20 b17 (neg2 b58) b444
  have b18 : ¬ v 18 := u6x0 (d20610 v h) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b33 : ¬ v 33 := u9x1 (d20556 v h) b79 b184 b194 b192 b182 (neg2 b3) b35 b6
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b5 : ¬ v 5 := u23x0 (d20611 v h) (neg2 b11) (neg2 b14) (neg2 b16) b149 b189 (neg2 b101) (neg2 b93) b187 b79 (neg2 b85) b59 (neg2 b19) b17 b18 (neg2 b58) b543 b444 b544 (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b13 : v 13 := u10x0 (d20316 v h) (neg2 b16) b544 b5 (neg2 b101) b243 (neg2 b29) b2 b18 (neg2 b9)
  have b7 : ¬ v 7 := u3x0 (d18679 v h) (neg2 b13) (neg2 b39)
  have b12 : ¬ v 12 := u4x2 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b14)
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b22 : v 22 := u10x0 (d20305 v h) b544 b310 b358 b12 b149 (neg2 b93) (neg2 b85) b543 b18
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b34 : ¬ v 34 := u10x0 (d20228 v h) b584 b33 b7 b20 b59 (neg2 b508) b2 (neg2 b58) (neg2 b9)
  have b60 : v 60 := u8x3 (d20440 v h) b23 (neg2 b93) b17 (neg2 b58) b576 b444 b18
  exact u3x3 h.g29.c2554 (neg2 b508) (neg2 b60) b34

theorem d20613 (v : Nat → Prop) (h : Inputs v) : v 287 ∨ ¬ v 2 ∨ v 18 ∨ v 21 ∨ ¬ v 379 ∨ ¬ v 376 ∨ v 61 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : ¬ v 287 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b453 : ¬ v 453 := u2x0 h.g26.c2339 b287
  have b461 : ¬ v 461 := u2x0 h.g27.c2361 b287
  exact u9x9 (d17333 v h) b61 b453 (neg2 b9) b461 (neg2 b379) (neg2 b376) b18 b21 (neg2 b2)

theorem d20614 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 281 ∨ ¬ v 287 ∨ v 26 ∨ v 607 ∨ ¬ v 29 ∨ v 61 ∨ v 608 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b101 : ¬ v 101 := u6x4 (d10268 v h) b27 (neg2 b287) b610 b608 b607
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  exact u6x6 (d5517 v h) b281 (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)

theorem d20615 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 20 ∨ v 17 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : ¬ v 18 := u6x0 (d20610 v h) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b2 : v 2 := u9x0 (d20612 v h) b194 b20 b17 b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b287 : v 287 := u8x0 (d20613 v h) (neg2 b2) b18 b21 (neg2 b379) (neg2 b376) b61 (neg2 b9)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b335 : ¬ v 335 := u3x1 h.g39.c3455 (neg2 b614) b35
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b450 : ¬ v 450 := u2x0 h.g26.c2331 b335
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b281 : ¬ v 281 := u5x4 (d5657 v h) b18 b444 b443 (neg2 b329)
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  have b33 : ¬ v 33 := u8x6 (d15801 v h) b61 b17 (neg2 b34) b450 b454 (neg2 b376) b18
  have b5 : ¬ v 5 := u9x0 (d20614 v h) b281 (neg2 b287) b26 b607 (neg2 b29) b61 b608 (neg2 b9)
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2090 (neg2 b390) b323

theorem d20616 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 18 ∨ v 21 ∨ ¬ v 58 ∨ v 61 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b287 : v 287 := u8x0 (d20613 v h) (neg2 b2) b18 b21 (neg2 b379) (neg2 b376) b61 (neg2 b9)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b335 : ¬ v 335 := u2x1 h.g25.c2217 (neg2 b422)
  have b454 : ¬ v 454 := u2x0 h.g26.c2342 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b453 : v 453 := u5x2 (d9928 v h) b61 (neg2 b376) b18 b454
  have b461 : v 461 := u5x3 (d9936 v h) b61 (neg2 b379) b21 b462
  have b42 : v 42 := u2x1 h.g26.c2341 (neg2 b453)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  exact u4x4 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42) (neg2 b45)

theorem d20617 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 17 ∨ v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b18 : ¬ v 18 := u6x0 (d20610 v h) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b137 : v 137 := u6x0 (d20616 v h) b18 b21 (neg2 b58) b61 (neg2 b9)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b20 : v 20 := u8x1 (d20615 v h) (neg2 b102) b17 b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b19 : v 19 := u6x1 (d18236 v h) b17 (neg2 b93) b576 (neg2 b58) b444
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b5 : ¬ v 5 := u23x0 (d20611 v h) (neg2 b11) (neg2 b14) (neg2 b16) b149 b189 (neg2 b101) (neg2 b93) b187 b79 (neg2 b85) b59 (neg2 b19) b17 b18 (neg2 b58) b543 b444 b544 (neg2 b29) b608 (neg2 b3) (neg2 b9)
  have b13 : v 13 := u10x0 (d20316 v h) (neg2 b16) b544 b5 (neg2 b101) b243 (neg2 b29) b2 b18 (neg2 b9)
  have b7 : v 7 := u10x3 (d20317 v h) b35 (neg2 b508) (neg2 b20) b5 b17 b2 b444 b18 (neg2 b9)
  exact u3x3 (d18679 v h) (neg2 b7) (neg2 b13) (neg2 b39)

theorem d20618 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 18 ∨ v 21 ∨ ¬ v 379 ∨ ¬ v 376 ∨ v 61 ∨ v 612 ∨ ¬ v 63 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b287 : v 287 := u8x0 (d20613 v h) (neg2 b2) b18 b21 (neg2 b379) (neg2 b376) b61 (neg2 b9)
  have b4 : v 4 := u8x2 (d14960 v h) b6 (neg2 b377) b444 b544 (neg2 b85) b18 b60
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : v 329 := u2x1 h.g25.c2216 (neg2 b422)
  have b38 : v 38 := u3x2 h.g39.c3458 (neg2 b614) (neg2 b353)
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  have b34 : v 34 := u3x2 h.g39.c3454 (neg2 b614) (neg2 b329)
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d20619 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 25 ∨ ¬ v 34 ∨ v 224 ∨ v 30 ∨ v 2 ∨ ¬ v 101 ∨ v 223 ∨ ¬ v 58 ∨ v 608 ∨ ¬ v 63 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b222 : v 222 := u4x2 (d18864 v h) b224 b223 b20
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b305 : v 305 := u5x0 (d10151 v h) b554 b552 b551 (neg2 b87)
  exact u6x6 (d10267 v h) b30 (neg2 b305) b610 b608 (neg2 b101) b607

theorem d20620 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 27 ∨ v 23 ∨ ¬ v 93 ∨ v 18 ∨ v 576 ∨ ¬ v 379 ∨ v 575 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 29 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b578 : v 578 := u9x1 (d20429 v h) (neg2 b93) b23 b60 b411 b575 b576 b444 b18
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  exact u3x3 h.g35.c3075 (neg2 b578) (neg2 b329) b18

theorem d20621 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b555 : ¬ v 555 := u3x0 h.g32.c2836 (neg2 b377) b35
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b18 : ¬ v 18 := u6x0 (d20610 v h) b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b137 : v 137 := u6x0 (d20616 v h) b18 b21 (neg2 b58) b61 (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b2 : ¬ v 2 := u12x0 (d20618 v h) (neg2 b102) (neg2 b85) b18 b21 (neg2 b379) (neg2 b376) b61 b612 (neg2 b63) b35 (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b19 : v 19 := u7x0 (d20326 v h) (neg2 b63) b576 b2 b444 b18 b10
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b17 : v 17 := u7x1 (d20617 v h) b2 b21 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b34 : v 34 := u3x2 h.g8.c764 (neg2 b137) (neg2 b88)
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  have b556 : ¬ v 556 := u2x0 h.g32.c2841 b64
  have b13 : v 13 := u10x0 (d20316 v h) (neg2 b16) b544 b5 (neg2 b101) b243 (neg2 b29) b2 b18 (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b27 : v 27 := u10x5 (d18055 v h) b23 b31 b608 b576 (neg2 b101) (neg2 b93) b444 (neg2 b58) b443
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b20 : v 20 := u12x0 (d20619 v h) b25 (neg2 b34) b224 b30 b2 (neg2 b101) b223 (neg2 b58) b608 (neg2 b63) (neg2 b9)
  have b33 : ¬ v 33 := u3x0 (d18721 v h) (neg2 b17) (neg2 b20)
  have b60 : v 60 := u12x0 (d20620 v h) (neg2 b27) b23 (neg2 b93) b18 b576 (neg2 b379) b575 b444 (neg2 b377) (neg2 b29) (neg2 b9)
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b558 : ¬ v 558 := u3x0 h.g33.c2859 (neg2 b323) b33
  have b305 : ¬ v 305 := u6x1 (d10267 v h) b30 b610 b608 (neg2 b101) b607
  exact u5x5 (d10159 v h) b305 b558 b556 b555 (neg2 b88)

theorem d20622 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : v 21 := u5x0 (d20621 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b173 : v 173 := u4x0 (d17861 v h) b26 b136 b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b208 : ¬ v 208 := u6x0 (d17854 v h) b26 b136 b6 b444 (neg2 b68)
  have b20 : ¬ v 20 := u6x2 (d18360 v h) (neg2 b508) (neg2 b21) (neg2 b68) b444 (neg2 b18)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b34 : ¬ v 34 := u9x0 (d20563 v h) b184 b2 (neg2 b18) b576 (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b27 : ¬ v 27 := u9x0 (d20586 v h) (neg2 b102) b34 b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  have b15 : ¬ v 15 := u4x1 h.g0.c53 (neg2 b9) (neg2 b21) (neg2 b24)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b323 : v 323 := u7x0 (d20086 v h) (neg2 b24) b15 b2 b59 (neg2 b58) (neg2 b18)
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20623 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 17 ∨ v 18 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 508 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b12 : v 12 := u10x4 (d20305 v h) b22 b544 b310 b358 b149 (neg2 b93) (neg2 b85) b543 b18
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b19 : v 19 := u8x3 (d18746 v h) (neg2 b78) b340 b444 b292 (neg2 b85) (neg2 b93) b6
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  exact u9x9 (d20385 v h) b86 b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)

theorem d20624 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 26 ∨ v 18 ∨ ¬ v 21 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u4x0 (d17861 v h) b26 b136 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  exact u8x8 (d19130 v h) (neg2 b21) b78 b148 b26 b153 b99 (neg2 b29) b18

theorem d20625 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 101 ∨ ¬ v 78 ∨ v 26 ∨ v 607 ∨ v 61 ∨ v 608 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  exact u9x9 (d20588 v h) b610 (neg2 b78) (neg2 b101) b27 b26 b607 b444 b608 b6

theorem d20626 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 60 ∨ v 18 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 377 ∨ ¬ v 29 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  exact u5x5 (d5657 v h) b18 b444 b443 (neg2 b329) (neg2 b281)

theorem d20627 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u5x0 (d20622 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b21 : v 21 := u5x0 (d20621 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : v 2 := u8x0 (d20623 v h) b17 b18 (neg2 b21) (neg2 b58) (neg2 b508) b35 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b78 : v 78 := u7x0 (d20624 v h) b26 b18 (neg2 b21) b444 (neg2 b508) (neg2 b9)
  have b19 : ¬ v 19 := u8x7 (d9527 v h) (neg2 b78) b6 (neg2 b21) b10 b60 b444 b18
  have b20 : v 20 := u5x0 (d20243 v h) b17 b19 (neg2 b58) b444
  have b8 : v 8 := u9x0 (d20414 v h) (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b69 : ¬ v 69 := u4x3 (d19714 v h) b33 b18 (neg2 b20)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b27 : ¬ v 27 := u8x0 (d20626 v h) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b29) (neg2 b9)
  have b101 : ¬ v 101 := u8x1 (d20625 v h) b27 (neg2 b78) b26 b607 b61 b608 b6
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b86 : ¬ v 86 := u12x1 (d18613 v h) (neg2 b29) (neg2 b94) b79 (neg2 b58) b17 b27 b443 b444 b19 b5 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d20628 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 69 ∨ v 18 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 508 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b12 : v 12 := u10x4 (d20305 v h) b22 b544 b310 b358 b149 (neg2 b93) (neg2 b85) b543 b18
  have b79 : ¬ v 79 := u8x4 (d17987 v h) b22 b544 b310 b358 (neg2 b93) (neg2 b85) b543
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b19 : v 19 := u8x3 (d18746 v h) (neg2 b78) b340 b444 b292 (neg2 b85) (neg2 b93) b6
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  exact u9x9 (d20385 v h) b86 b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)

theorem d20629 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b58 : v 58 := u5x0 (d20561 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b21 : v 21 := u5x0 (d20621 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b18 : ¬ v 18 := u5x0 (d20622 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b17 : v 17 := u5x0 (d20627 v h) (neg2 b508) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u2x1 (d14891 v h) (neg2 b17)
  have b2 : v 2 := u8x0 (d20628 v h) b69 b18 (neg2 b21) (neg2 b58) (neg2 b508) b35 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u8x0 (d20626 v h) b60 b18 (neg2 b58) b444 (neg2 b377) (neg2 b29) (neg2 b9)
  have b78 : v 78 := u7x0 (d20624 v h) b26 b18 (neg2 b21) b444 (neg2 b508) (neg2 b9)
  have b101 : ¬ v 101 := u8x1 (d20625 v h) b27 (neg2 b78) b26 b607 b61 b608 b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b19 : ¬ v 19 := u9x1 (d14587 v h) (neg2 b21) (neg2 b78) b18 b444 (neg2 b3) b6 (neg2 b17) b60
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b102 : ¬ v 102 := u10x4 (d18741 v h) b339 (neg2 b86) b289 b337 b35 b443 b19 b444 b291
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b20 : v 20 := u4x3 (d18864 v h) b224 b223 b222
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  exact u9x9 (d20414 v h) b8 (neg2 b21) b60 (neg2 b20) (neg2 b379) (neg2 b378) b444 b18 b10

theorem d20630 (v : Nat → Prop) (h : Inputs v) : v 608 ∨ v 27 ∨ v 26 ∨ ¬ v 101 ∨ v 60 ∨ v 444 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b608 : ¬ v 608 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b610 : ¬ v 610 := u5x0 (d20598 v h) b27 b26 b61 b6
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b287 : ¬ v 287 := u6x1 (d10268 v h) b27 b610 b608 (neg2 b101) b607
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  exact u2x2 h.g25.c2217 (neg2 b422) (neg2 b335)

theorem d20631 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 69 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b608 : v 608 := u7x0 (d20630 v h) b27 b26 (neg2 b101) b60 b444 b6
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b7 : ¬ v 7 := u4x0 h.g0.c75 (neg2 b9) (neg2 b28) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b214 : v 214 := u4x2 (d18868 v h) b213 b7 b212
  exact u2x2 h.g12.c1069 (neg2 b214) b15

theorem d20632 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 608 ∨ ¬ v 27 ∨ ¬ v 379 ∨ v 26 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 60 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b607 : ¬ v 607 := u3x0 h.g38.c3388 (neg2 b376) b26
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b421 : ¬ v 421 := u2x0 h.g25.c2213 b281
  have b429 : ¬ v 429 := u2x0 h.g25.c2235 b281
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b51 : v 51 := u2x1 h.g25.c2218 (neg2 b422)
  have b53 : v 53 := u2x1 h.g25.c2240 (neg2 b430)
  exact u4x4 h.g5.c491 (neg2 b27) (neg2 b29) (neg2 b51) (neg2 b53)

theorem d20633 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 304 ∨ v 352 ∨ v 507 ∨ ¬ v 85 ∨ ¬ v 93 ∨ v 21 ∨ v 508 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : ¬ v 82 := u2x1 h.g26.c2281 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  exact u10x10 (d18396 v h) (neg2 b93) b349 b301 b352 b304 b21 (neg2 b85) b508 b507 b10

theorem d20634 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 444 ∨ v 21 ∨ v 508 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b507 : ¬ v 507 := u3x0 (d18967 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b352 : ¬ v 352 := u3x0 (d13653 v h) b208 (neg2 b69)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b304 : ¬ v 304 := u5x0 (d19223 v h) (neg2 b102) b207 b208 (neg2 b69)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b63 : ¬ v 63 := u9x0 (d14881 v h) b351 b303 b304 b10 b508 b352 b507 (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b27 : v 27 := u4x0 (d20631 v h) (neg2 b69) b444 (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b19 : v 19 := u13x10 (d20035 v h) b21 b508 b243 (neg2 b29) b575 b507 (neg2 b93) b177 b443 b444 b5 (neg2 b9)
  have b377 : v 377 := u9x0 (d20633 v h) b304 b352 b507 (neg2 b85) (neg2 b93) b21 b508 b10
  have b608 : v 608 := u9x1 (d20632 v h) (neg2 b377) (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b20 : ¬ v 20 := u4x1 h.g3.c322 (neg2 b19) (neg2 b27) (neg2 b28)
  have b24 : ¬ v 24 := u4x1 h.g3.c326 (neg2 b19) (neg2 b27) (neg2 b32)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  exact u2x2 h.g12.c1097 (neg2 b224) b24

theorem d20635 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 608 ∨ v 27 ∨ ¬ v 101 ∨ v 444 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  exact u7x7 (d20630 v h) b608 b27 b26 (neg2 b101) b60 b444 b6

theorem d20636 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 26 ∨ v 27 ∨ v 2 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b576 : v 576 := u11x5 (d18227 v h) (neg2 b26) b17 b508 (neg2 b31) (neg2 b93) (neg2 b58) b443 (neg2 b29) b444 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c208 (neg2 b14) (neg2 b26) (neg2 b31)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b323 : v 323 := u7x0 (d20145 v h) b13 (neg2 b65) (neg2 b26) b2 b59 (neg2 b58)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  exact u6x6 (d20222 v h) (neg2 b323) b33 b17 b508 b21 b444

theorem d20637 (v : Nat → Prop) (h : Inputs v) : v 608 ∨ v 27 ∨ v 2 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b608 : ¬ v 608 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b26 : v 26 := u6x0 (d20635 v h) b608 b27 (neg2 b101) b444 b6
  have b17 : v 17 := u11x0 (d20636 v h) (neg2 b26) b27 b2 (neg2 b29) b444 b21 (neg2 b18) b508 (neg2 b3) (neg2 b9)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  have b576 : ¬ v 576 := u2x0 (d18705 v h) b20
  have b5 : v 5 := u7x1 (d17801 v h) b33 b508 b444 b21 (neg2 b58) b443
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  exact u10x10 (d20091 v h) (neg2 b13) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)

theorem d20638 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 2 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b608 : v 608 := u10x0 (d20637 v h) b27 b2 (neg2 b29) b444 b21 (neg2 b18) b508 (neg2 b3) (neg2 b9)
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b7 : ¬ v 7 := u4x0 h.g0.c75 (neg2 b9) (neg2 b28) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b40 : ¬ v 40 := u3x2 (d18723 v h) (neg2 b28) (neg2 b32)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b212 : v 212 := u5x4 (d18869 v h) b213 b7 (neg2 b58) b214
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b4 : ¬ v 4 := u4x0 h.g2.c209 (neg2 b16) (neg2 b26) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g2.c218 (neg2 b16) (neg2 b28) (neg2 b32)
  exact u7x7 (d20187 v h) b8 (neg2 b85) b544 b4 b508 (neg2 b58) b10

theorem d20639 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b27 : v 27 := u9x0 (d20638 v h) b2 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b19 : v 19 := u10x1 (d18738 v h) (neg2 b85) b443 b292 b289 (neg2 b93) b337 b6 b444 b340
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d20640 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 38 ∨ v 5 ∨ ¬ v 102 ∨ v 17 ∨ v 301 ∨ v 349 ∨ ¬ v 208 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 29 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ v 508 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b576 : v 576 := u11x0 (d18349 v h) (neg2 b93) (neg2 b2) b17 (neg2 b20) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b64 : ¬ v 64 := u3x1 h.g35.c3063 (neg2 b576) b22
  have b28 : ¬ v 28 := u3x0 (d18722 v h) (neg2 b37) (neg2 b29)
  have b30 : ¬ v 30 := u4x1 h.g5.c443 (neg2 b29) (neg2 b37) (neg2 b38)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b580 : ¬ v 580 := u2x0 (d18662 v h) b28
  exact u11x11 (d18136 v h) b22 b30 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443

theorem d20641 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 17 ∨ v 101 ∨ v 27 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b2 : v 2 := u8x0 (d20639 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b19 : v 19 := u10x4 (d18749 v h) b35 (neg2 b102) b443 b289 (neg2 b94) b444 b337 b27 (neg2 b86)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b8 : ¬ v 8 := u10x1 (d18416 v h) b137 b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b93 : ¬ v 93 := u19x0 (d20640 v h) (neg2 b38) b5 (neg2 b102) b17 b301 b349 (neg2 b208) b27 (neg2 b2) (neg2 b29) (neg2 b58) b59 (neg2 b378) b444 b21 (neg2 b18) b508 b443
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b184 : v 184 := u5x1 (d18892 v h) b183 b182 b79 b6
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b584 : v 584 := u8x1 (d18419 v h) b39 (neg2 b95) b35 b508 (neg2 b58) b443 b444
  have b65 : ¬ v 65 := u7x0 (d5237 v h) b444 b39 (neg2 b102) (neg2 b78) b35 b40
  exact u2x2 h.g36.c3138 (neg2 b584) b65

theorem d20642 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 17 ∨ ¬ v 2 ∨ v 373 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b63 : ¬ v 63 := u9x4 (d20585 v h) b19 b17 (neg2 b18) b21 (neg2 b378) (neg2 b58) b373 b444
  have b20 : v 20 := u5x0 (d20243 v h) b17 b19 (neg2 b58) b444
  have b34 : v 34 := u8x2 (d20154 v h) b35 b63 (neg2 b2) b21 (neg2 b58) b444 (neg2 b5)
  exact u3x3 (d18683 v h) (neg2 b34) (neg2 b20) (neg2 b18)

theorem d20643 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 101 ∨ v 27 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b2 : v 2 := u8x0 (d20639 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b102 : ¬ v 102 := u11x0 (d20641 v h) b17 b101 b27 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u10x0 (d20642 v h) b17 (neg2 b2) b373 (neg2 b58) (neg2 b378) b444 b21 (neg2 b18) b35
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b34 : ¬ v 34 := u15x0 (d20483 v h) (neg2 b95) b193 b178 b301 b349 (neg2 b86) (neg2 b2) b35 b508 b21 b5 (neg2 b58) b79 (neg2 b9)
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b37 : v 37 := u10x4 (d18747 v h) b304 (neg2 b95) b301 b349 b21 b352 b508 (neg2 b86) b507
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b213 : v 213 := u5x3 (d18735 v h) (neg2 b136) b7 b214 b212
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d20644 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 27 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u8x0 (d20639 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b17 : v 17 := u10x0 (d20643 v h) b101 b27 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b102 : v 102 := u8x0 (d20165 v h) b252 b257 (neg2 b17) b81 (neg2 b3) b21 b10
  have b19 : v 19 := u9x2 (d18265 v h) b35 (neg2 b95) (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u10x1 (d18416 v h) b137 b508 b138 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b9)
  have b20 : ¬ v 20 := u11x6 (d18620 v h) (neg2 b17) b508 (neg2 b68) (neg2 b58) (neg2 b3) b443 b444 b5 (neg2 b18) (neg2 b9)
  exact u7x7 (d20207 v h) b101 b217 b222 b20 (neg2 b17) b8 (neg2 b3)

theorem d20645 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 81 ∨ ¬ v 86 ∨ v 5 ∨ v 79 ∨ v 17 ∨ v 576 ∨ v 7 ∨ ¬ v 32 ∨ v 189 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b20 : ¬ v 20 := u11x4 (d18349 v h) b576 (neg2 b93) (neg2 b2) b17 (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b212 : v 212 := u7x5 (d19083 v h) b7 b94 (neg2 b18) b20 (neg2 b2) b222
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b23 : v 23 := u9x0 (d18246 v h) b17 b22 (neg2 b86) (neg2 b93) b20 (neg2 b58) b443 b444
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g4.c336 (neg2 b23) (neg2 b24) (neg2 b31) (neg2 b32)

theorem d20646 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 17 ∨ v 27 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b2 : v 2 := u8x0 (d20639 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : v 101 := u9x0 (d20644 v h) b27 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b608 : v 608 := u6x1 (d20635 v h) b26 b27 (neg2 b101) b444 b6
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b5 : ¬ v 5 := u10x0 (d20642 v h) b17 (neg2 b2) b373 (neg2 b58) (neg2 b378) b444 b21 (neg2 b18) b35
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b25 : ¬ v 25 := u3x1 (d18724 v h) (neg2 b28) (neg2 b33)
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b40 : ¬ v 40 := u3x2 (d18723 v h) (neg2 b28) (neg2 b32)
  have b576 : ¬ v 576 := u4x2 (d19006 v h) (neg2 b28) (neg2 b66) (neg2 b32)
  have b7 : ¬ v 7 := u4x0 h.g0.c75 (neg2 b9) (neg2 b28) (neg2 b29)
  have b37 : ¬ v 37 := u3x1 (d18722 v h) (neg2 b28) (neg2 b29)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b173 : ¬ v 173 := u19x0 (d20645 v h) b81 (neg2 b86) b5 b79 b17 b576 b7 (neg2 b32) b189 b27 (neg2 b2) (neg2 b58) b59 (neg2 b378) b444 b21 (neg2 b18) b443
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b213 : v 213 := u5x0 (d18869 v h) b7 (neg2 b58) b214 b212
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  exact u5x5 (d18852 v h) b316 (neg2 b311) b23 b313 (neg2 b86)

theorem d20647 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 27 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b2 : v 2 := u8x0 (d20639 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : v 101 := u9x0 (d20644 v h) b27 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b608 : v 608 := u6x1 (d20635 v h) b26 b27 (neg2 b101) b444 b6
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b40 : ¬ v 40 := u3x2 (d18723 v h) (neg2 b28) (neg2 b32)
  have b584 : ¬ v 584 := u3x0 h.g36.c3146 (neg2 b66) b40
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b61 : ¬ v 61 := u2x1 (d18714 v h) b27
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b5 : ¬ v 5 := u10x0 (d20642 v h) b17 (neg2 b2) b373 (neg2 b58) (neg2 b378) b444 b21 (neg2 b18) b35
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b25 : ¬ v 25 := u3x1 (d18724 v h) (neg2 b28) (neg2 b33)
  have b102 : ¬ v 102 := u10x0 (d20646 v h) b17 b27 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b20 : ¬ v 20 := u13x9 (d18632 v h) b584 b35 (neg2 b33) (neg2 b95) b61 b17 b508 (neg2 b58) b443 b444 b5 (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b548 : ¬ v 548 := u2x0 (d18704 v h) b20
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b1 : v 1 := u7x0 (d18425 v h) b17 b25 (neg2 b101) (neg2 b86) (neg2 b94) (neg2 b58)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b11 : ¬ v 11 := u11x0 (d18426 v h) (neg2 b78) (neg2 b1) (neg2 b3) (neg2 b101) b548 (neg2 b86) (neg2 b94) b547 (neg2 b29) (neg2 b9)
  exact u2x2 h.g10.c925 (neg2 b177) b11

theorem d20648 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 301 ∨ v 349 ∨ v 81 ∨ ¬ v 102 ∨ ¬ v 17 ∨ v 37 ∨ v 507 ∨ v 21 ∨ v 508 ∨ ¬ v 3 ∨ v 35 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b88 : ¬ v 88 := u10x0 (d18752 v h) b301 b349 b507 b303 b351 b352 b304 b508 b37
  have b86 : ¬ v 86 := u10x4 (d20451 v h) b37 b21 b301 b349 (neg2 b102) b303 b351 b508 b507
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b173 : v 173 := u2x1 (d18831 v h) b172
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d20649 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 17 ∨ v 40 ∨ v 37 ∨ ¬ v 2 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b20 : ¬ v 20 := u8x5 (d19287 v h) b63 b21 (neg2 b376) b443 (neg2 b18) b444 (neg2 b17)
  have b19 : v 19 := u6x1 (d20152 v h) b20 b508 b21 (neg2 b58) b444
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b544 : ¬ v 544 := u2x0 (d18698 v h) b8
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b93 : ¬ v 93 := u13x0 (d20648 v h) b301 b349 b81 (neg2 b102) (neg2 b17) b37 b507 b21 b508 (neg2 b3) b35 b10
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b95 : ¬ v 95 := u10x1 (d18747 v h) b304 b301 b349 b37 b21 b352 b508 (neg2 b86) b507
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

theorem d20650 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : v 2 := u8x0 (d20639 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b101 : v 101 := u9x0 (d20644 v h) b27 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b608 : v 608 := u6x1 (d20635 v h) b26 b27 (neg2 b101) b444 b6
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b37 : ¬ v 37 := u3x1 (d18722 v h) (neg2 b28) (neg2 b29)
  have b40 : ¬ v 40 := u3x2 (d18723 v h) (neg2 b28) (neg2 b32)
  have b17 : v 17 := u9x0 (d20647 v h) b27 (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b102 : ¬ v 102 := u11x0 (d20649 v h) (neg2 b17) b40 b37 (neg2 b2) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u3x1 (d18797 v h) (neg2 b243) b207
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b136 : v 136 := u6x2 (d17854 v h) (neg2 b208) b26 b6 b444 (neg2 b68)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  exact u8x8 (d20165 v h) b102 b252 b257 (neg2 b17) b81 (neg2 b3) b21 b10

theorem d20651 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 554 ∨ ¬ v 281 ∨ v 26 ∨ ¬ v 29 ∨ v 551 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b551 : ¬ v 551 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b552 : v 552 := u6x3 (d10157 v h) (neg2 b281) b26 b554 b551 (neg2 b87)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : v 64 := u2x1 h.g32.c2800 (neg2 b552)
  exact u2x2 (d18709 v h) b30 (neg2 b64)

theorem d20652 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 582 ∨ ¬ v 281 ∨ v 26 ∨ ¬ v 29 ∨ v 579 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : v 213 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inl z))
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b580 : v 580 := u6x5 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94)
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  exact u2x2 h.g35.c3097 (neg2 b580) b65

theorem d20653 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ v 213 ∨ v 212 ∨ ¬ v 29 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b608 : v 608 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u2x1 (d18661 v h) (neg2 b608)
  have b32 : v 32 := u2x1 (d18686 v h) (neg2 b66)
  have b7 : ¬ v 7 := u4x0 h.g0.c75 (neg2 b9) (neg2 b28) (neg2 b29)
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b214 : v 214 := u5x3 (d18869 v h) b213 b7 (neg2 b58) b212
  exact u2x2 h.g12.c1069 (neg2 b214) b15

theorem d20654 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b2 : v 2 := u8x0 (d20639 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b27 : v 27 := u8x0 (d20650 v h) (neg2 b29) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b582 : ¬ v 582 := u3x0 h.g35.c3116 (neg2 b329) b26
  have b554 : ¬ v 554 := u3x0 h.g32.c2819 (neg2 b329) b26
  have b212 : ¬ v 212 := u7x0 (d20651 v h) b554 (neg2 b281) b26 (neg2 b29) b551 (neg2 b9)
  have b213 : ¬ v 213 := u7x0 (d20652 v h) b582 (neg2 b281) b26 (neg2 b29) b579 (neg2 b9)
  have b608 : ¬ v 608 := u6x0 (d20653 v h) b213 b212 (neg2 b29) (neg2 b58) (neg2 b9)
  have b101 : ¬ v 101 := u9x5 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b29) b60 (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b208 : v 208 := u3x1 (d18930 v h) b101 b207
  have b7 : v 7 := u5x1 (d18869 v h) b213 (neg2 b58) b214 b212
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b580 : v 580 := u6x5 (d10213 v h) (neg2 b281) b26 b582 b579 (neg2 b94)
  exact u2x2 (d18662 v h) (neg2 b580) b28

theorem d20655 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 33 ∨ ¬ v 37 ∨ v 29 ∨ v 59 ∨ ¬ v 378 ∨ ¬ v 68 ∨ v 444 ∨ v 21 ∨ ¬ v 18 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b264 : v 264 := u5x0 (d18793 v h) b81 b263 b262 b29
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b5 : ¬ v 5 := u8x7 (d20154 v h) b35 b63 b34 (neg2 b2) b21 (neg2 b58) b444
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : v 213 := u5x3 (d18735 v h) (neg2 b136) b7 b214 b212
  have b20 : v 20 := u7x6 (d19084 v h) b7 (neg2 b2) b222 b101 b212 (neg2 b18)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b187 : v 187 := u5x1 (d18903 v h) b189 b79 b27 b188
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b40 : ¬ v 40 := u4x3 h.g5.c447 (neg2 b30) (neg2 b32) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c107 (neg2 b9) (neg2 b37) (neg2 b38)
  have b65 : ¬ v 65 := u7x0 (d5237 v h) b444 b39 (neg2 b102) (neg2 b78) b35 b40
  have b178 : v 178 := u8x3 (d17928 v h) b11 b5 b214 b29 b7 (neg2 b58) b21
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  exact u11x11 (d18349 v h) b576 (neg2 b93) (neg2 b2) b17 (neg2 b20) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)

theorem d20656 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 27 ∨ v 81 ∨ v 289 ∨ v 337 ∨ v 340 ∨ v 292 ∨ ¬ v 102 ∨ ¬ v 208 ∨ ¬ v 377 ∨ v 444 ∨ v 21 ∨ v 508 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : ¬ v 24 := u9x0 (d18372 v h) b508 (neg2 b19) (neg2 b27) (neg2 b20) (neg2 b102) (neg2 b377) b443 b444
  exact u2x2 h.g14.c1235 (neg2 b259) b24

theorem d20657 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b29 : ¬ v 29 := u7x0 (d20654 v h) b444 b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u2x0 (d18726 v h) b29
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u4x0 (d18765 v h) (neg2 b208) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b5 : ¬ v 5 := u8x7 (d20154 v h) b35 b63 b34 (neg2 b2) b21 (neg2 b58) b444
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b27 : v 27 := u12x0 (d20655 v h) (neg2 b33) (neg2 b37) b29 b59 (neg2 b378) (neg2 b68) b444 b21 (neg2 b18) b35 (neg2 b9)
  have b93 : ¬ v 93 := u14x0 (d20656 v h) (neg2 b27) b81 b289 b337 b340 b292 (neg2 b102) (neg2 b208) (neg2 b377) b444 b21 b508 b443
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b11 : v 11 := u8x0 (d17928 v h) b5 b214 b178 b29 b7 (neg2 b58) b21
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b37)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b79 : v 79 := u5x4 (d18904 v h) b193 b35 b194 b192
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b353 : ¬ v 353 := u5x0 (d18889 v h) b358 b355 (neg2 b95) b38
  have b305 : ¬ v 305 := u5x0 (d18924 v h) b310 b38 b307 (neg2 b95)
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d20658 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 29 ∨ v 63 ∨ v 576 ∨ v 548 ∨ ¬ v 20 ∨ ¬ v 61 ∨ v 21 ∨ ¬ v 18 ∨ v 508 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b60 : ¬ v 60 := u11x0 (d20051 v h) (neg2 b29) (neg2 b68) (neg2 b58) b59 b17 b576 b548 (neg2 b61) b5 (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  have b509 : ¬ v 509 := u3x0 h.g29.c2562 (neg2 b281) b34
  exact u5x5 (d10126 v h) b34 (neg2 b329) b509 b508 b507

theorem d20659 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b444 : v 444 := u6x0 (d20657 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b69 : v 69 := u11x0 (d20658 v h) (neg2 b29) b63 b576 b548 (neg2 b20) (neg2 b61) b21 (neg2 b18) b508 (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b19 : v 19 := u10x1 (d5737 v h) (neg2 b61) b21 (neg2 b18) (neg2 b93) (neg2 b85) b507 b63 b6 b10
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b65 : ¬ v 65 := u3x0 (d17518 v h) (neg2 b19) (neg2 b444)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b33 : ¬ v 33 := u9x1 (d20556 v h) b79 b184 b194 b192 b182 (neg2 b3) b35 b6
  exact u16x16 (d15165 v h) (neg2 b193) (neg2 b9) (neg2 b102) (neg2 b2) b21 b411 b575 b612 b508 (neg2 b379) b576 (neg2 b381) b60 b10 b33 b59

theorem d20660 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b444 : v 444 := u6x0 (d20657 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b92 : ¬ v 92 := u5x1 (d11358 v h) b6 b2 (neg2 b61) b70
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b19 : v 19 := u8x5 (d6313 v h) b21 b136 b507 (neg2 b444) b6 (neg2 b18) b10
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b192 : v 192 := u9x4 (d20556 v h) b79 (neg2 b33) b184 b194 b182 (neg2 b3) b35 b6
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  exact u4x4 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b37) (neg2 b38)

theorem d20661 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u6x0 (d20660 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b29 : ¬ v 29 := u6x0 (d20659 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u6x0 (d20657 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b19 : v 19 := u10x1 (d5737 v h) (neg2 b61) b21 (neg2 b18) (neg2 b93) (neg2 b85) b507 b63 b6 b10
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b101 : ¬ v 101 := u3x0 (d19526 v h) (neg2 b94) b29
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b65 : ¬ v 65 := u3x0 (d17518 v h) (neg2 b19) (neg2 b444)
  have b8 : v 8 := u8x0 (d20083 v h) b101 b138 b217 (neg2 b69) (neg2 b444) (neg2 b18) (neg2 b9)
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b33 : ¬ v 33 := u3x1 (d18658 v h) (neg2 b8) (neg2 b3)
  exact u16x16 (d15165 v h) (neg2 b193) (neg2 b9) (neg2 b102) (neg2 b2) b21 b411 b575 b612 b508 (neg2 b379) b576 (neg2 b381) b60 b10 b33 b59

theorem d20662 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 102 ∨ v 17 ∨ ¬ v 68 ∨ v 7 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 444 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  have b33 : ¬ v 33 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b38)
  exact u6x6 (d20489 v h) (neg2 b275) b17 b33 (neg2 b68) b21 (neg2 b444)

theorem d20663 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 68 ∨ v 7 ∨ ¬ v 444 ∨ v 21 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b575 : ¬ v 575 := u3x0 h.g35.c3053 (neg2 b379) b21
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b323 : v 323 := u8x0 (d20078 v h) b7 b21 (neg2 b93) b17 (neg2 b58) (neg2 b444) (neg2 b18)
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b299 : ¬ v 299 := u6x1 (d10206 v h) b21 b576 b578 b575 (neg2 b93)
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  exact u2x2 h.g30.c2596 (neg2 b518) b50

theorem d20664 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 60 ∨ v 193 ∨ v 183 ∨ v 17 ∨ ¬ v 68 ∨ v 7 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 444 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b95 : ¬ v 95 := u12x0 (d20662 v h) (neg2 b102) b17 (neg2 b68) b7 (neg2 b2) b34 (neg2 b444) b21 (neg2 b3) b35 (neg2 b9)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b182 : v 182 := u5x2 (d18892 v h) b183 b184 b79 b6
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b33 : ¬ v 33 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b38)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  exact u6x6 (d20489 v h) (neg2 b275) b17 b33 (neg2 b68) b21 (neg2 b444)

theorem d20665 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b444 : v 444 := u6x0 (d20657 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b603 : ¬ v 603 := u3x0 h.g38.c3350 (neg2 b379) b21
  have b29 : ¬ v 29 := u6x0 (d20659 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b551 : ¬ v 551 := u3x0 h.g32.c2797 (neg2 b379) b29
  have b2 : v 2 := u6x0 (d20660 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b68 : v 68 := u6x0 (d20661 v h) b21 (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b17 : ¬ v 17 := u8x5 (d19938 v h) b548 b576 (neg2 b20) b63 b21 (neg2 b68) (neg2 b18)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b93 : ¬ v 93 := u6x0 (d20663 v h) (neg2 b68) b7 (neg2 b444) b21 (neg2 b18)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u3x2 (d18962 v h) b137 b138
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b102 : ¬ v 102 := u14x0 (d20664 v h) b60 b193 b183 b17 (neg2 b68) b7 (neg2 b2) b34 (neg2 b444) b21 (neg2 b3) b35 (neg2 b9)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b263 : v 263 := u5x2 (d18793 v h) b264 b81 b262 b29
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b31 : v 31 := u2x1 h.g14.c1246 (neg2 b263)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b22 : ¬ v 22 := u4x2 h.g2.c194 (neg2 b12) (neg2 b14) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b26 : ¬ v 26 := u4x2 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b31)
  have b25 : ¬ v 25 := u4x2 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b31)
  have b19 : ¬ v 19 := u4x0 h.g3.c325 (neg2 b23) (neg2 b27) (neg2 b31)
  have b28 : ¬ v 28 := u4x2 h.g3.c329 (neg2 b20) (neg2 b23) (neg2 b31)
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b554 : ¬ v 554 := u3x0 h.g32.c2818 (neg2 b323) b25
  have b552 : ¬ v 552 := u2x0 (d18660 v h) b28
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b100 : ¬ v 100 := u9x1 (d15847 v h) b19 (neg2 b86) b22 (neg2 b61) b550 b606 b603 b547
  have b281 : ¬ v 281 := u6x0 (d10157 v h) b26 b554 b552 b551 (neg2 b87)
  have b5 : v 5 := u19x11 (d20484 v h) b100 (neg2 b23) b17 (neg2 b12) (neg2 b14) b193 b178 (neg2 b86) b35 b508 b21 (neg2 b58) b59 (neg2 b3) b547 b548 (neg2 b20) b79
  exact u6x6 (d5517 v h) b281 (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)

theorem d20666 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 11 ∨ v 154 ∨ v 253 ∨ ¬ v 21 ∨ ¬ v 18 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b4 : v 4 := u10x1 (d18599 v h) b60 (neg2 b3) (neg2 b85) b2 b508 b507 (neg2 b379) b373 b10
  have b78 : v 78 := u5x1 (d18841 v h) b26 b154 b152 b153
  have b17 : ¬ v 17 := u4x2 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b18)
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b20 : ¬ v 20 := u8x4 (d18637 v h) (neg2 b21) b17 (neg2 b68) (neg2 b58) b444 (neg2 b18) (neg2 b9)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  exact u2x2 h.g12.c1097 (neg2 b224) b24

theorem d20667 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b21 : v 21 := u5x0 (d20665 v h) (neg2 b18) (neg2 b3) b35 (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b444 : v 444 := u9x0 (d20666 v h) (neg2 b11) b154 b253 (neg2 b21) (neg2 b18) b508 (neg2 b3) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b17 : ¬ v 17 := u7x1 (d20240 v h) (neg2 b20) b2 (neg2 b21) (neg2 b58) (neg2 b18) b10
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b60 : v 60 := u10x9 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507
  have b275 : ¬ v 275 := u6x3 (d16281 v h) b17 b576 b548 (neg2 b323) (neg2 b68)
  exact u8x8 (d16438 v h) b275 (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)

theorem d20668 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 2 ∨ v 21 ∨ v 444 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b33 : ¬ v 33 := u9x1 (d20556 v h) b79 b184 b194 b192 b182 (neg2 b3) b35 b6
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b60 : v 60 := u7x3 (d15182 v h) b2 b508 (neg2 b379) b10 b33 b373
  have b323 : ¬ v 323 := u6x0 (d20222 v h) b33 b17 b508 b21 b444
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b8 : ¬ v 8 := u3x2 (d18678 v h) (neg2 b39) (neg2 b14)
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : v 15 := u7x1 (d20134 v h) b323 (neg2 b16) (neg2 b4) b2 b59 (neg2 b58)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d20670 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 17 ∨ v 95 ∨ v 2 ∨ v 21 ∨ v 444 ∨ v 18 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b60 : v 60 := u7x3 (d15182 v h) b2 b508 (neg2 b379) b10 b33 b373
  have b5 : v 5 := u7x1 (d17801 v h) b33 b508 b444 b21 (neg2 b58) b443
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d20671 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 21 ∨ v 444 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b17 : v 17 := u7x0 (d20668 v h) b2 b21 b444 (neg2 b3) b35 (neg2 b9)
  have b33 : v 33 := u10x0 (d20670 v h) (neg2 b17) b95 b2 b21 b444 b18 b508 (neg2 b3) (neg2 b9)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b79 : v 79 := u9x0 (d20556 v h) (neg2 b33) b184 b194 b192 b182 (neg2 b3) b35 b6
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b81 : ¬ v 81 := u5x1 (d18936 v h) b157 b159 b34 b158
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

theorem d20672 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 60 ∨ v 507 ∨ v 411 ∨ v 508 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g25.c2194 (neg2 b414) (neg2 b347) b10

theorem d20673 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20634 v h) b444 b21 b508 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b2 : v 2 := u6x0 (d20671 v h) b21 b444 (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b287 : ¬ v 287 := u7x0 (d20672 v h) b60 b507 b411 b508 b35 (neg2 b9)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b61 : v 61 := u8x6 (d20613 v h) b287 (neg2 b2) b18 b21 (neg2 b379) (neg2 b376) (neg2 b9)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b413 : v 413 := u5x3 (d10427 v h) (neg2 b61) b6 b414 b411
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d20674 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 21 ∨ v 444 ∨ v 18 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b544 : ¬ v 544 := u6x1 (d19389 v h) (neg2 b21) b148 (neg2 b29) b149 b18
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b79 : ¬ v 79 := u5x4 (d18876 v h) b147 b148 b18 b149
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b12 : v 12 := u10x4 (d20305 v h) b22 b544 b310 b358 b149 (neg2 b93) (neg2 b85) b543 b18
  have b19 : v 19 := u8x3 (d18746 v h) (neg2 b78) b340 b444 b292 (neg2 b85) (neg2 b93) b6
  have b254 : v 254 := u5x4 (d18947 v h) b252 (neg2 b78) b10 b253
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b27 : ¬ v 27 := u4x2 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b29)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b179 : v 179 := u9x3 (d20385 v h) b86 b79 b27 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  exact u2x2 h.g10.c931 (neg2 b179) b15

theorem d20675 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 444 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b21 : v 21 := u5x0 (d20673 v h) b444 (neg2 b3) b35 (neg2 b9)
  have b2 : v 2 := u6x0 (d20674 v h) (neg2 b21) b444 b18 b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b27 : v 27 := u4x0 (d20631 v h) (neg2 b69) b444 (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b99 : ¬ v 99 := u4x0 (d18965 v h) b8 b207 b208
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b78 : v 78 := u8x1 (d19130 v h) (neg2 b21) b148 b26 b153 b99 (neg2 b29) b18
  exact u8x8 (d18746 v h) (neg2 b78) b340 b444 b19 b292 (neg2 b85) (neg2 b93) b6

theorem d20676 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b21 : v 21 := u5x0 (d20673 v h) b444 (neg2 b3) b35 (neg2 b9)
  have b2 : v 2 := u6x0 (d20674 v h) (neg2 b21) b444 b18 b35 (neg2 b9)
  have b60 : ¬ v 60 := u5x0 (d20454 v h) (neg2 b2) b444 b18 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20675 v h) b444 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b287 : ¬ v 287 := u7x0 (d20672 v h) b60 b507 b411 b508 b35 (neg2 b9)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d20677 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  exact u9x9 (d20556 v h) b79 (neg2 b33) b184 b194 b192 b182 (neg2 b3) b35 b6

theorem d20678 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b507 : v 507 := u8x5 (d15055 v h) b10 b576 b508 (neg2 b379) b21 b18 (neg2 b69)
  have b33 : v 33 := u4x0 (d19714 v h) b18 (neg2 b20) (neg2 b69)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b243 : ¬ v 243 := u4x1 h.g41.c3888 (neg2 b173) (neg2 b444) (neg2 b507)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  exact u9x9 (d20556 v h) b79 (neg2 b33) b184 b194 b192 b182 (neg2 b3) b35 b6

theorem d20679 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 58 ∨ ¬ v 379 ∨ ¬ v 27 ∨ v 60 ∨ v 576 ∨ v 548 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b281 : v 281 := u7x0 (d14989 v h) (neg2 b58) (neg2 b27) b6 (neg2 b29) b10 b60
  have b329 : v 329 := u7x0 (d20569 v h) (neg2 b27) b60 (neg2 b379) (neg2 b377) (neg2 b29) (neg2 b9)
  exact u7x7 (d15336 v h) (neg2 b329) (neg2 b281) b6 b576 b548 (neg2 b376) b18

theorem d20680 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ ¬ v 33 ∨ v 184 ∨ v 194 ∨ v 79 ∨ ¬ v 3 ∨ v 35 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  exact u9x9 (d20556 v h) b79 (neg2 b33) b184 b194 b192 b182 (neg2 b3) b35 b6

theorem d20681 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 33 ∨ ¬ v 93 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b86 : v 86 := u8x0 (d20680 v h) (neg2 b33) b184 b194 b79 (neg2 b3) b35 b6
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u5x0 (d20678 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b2 : v 2 := u5x0 (d20677 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b12 : v 12 := u10x1 (d17840 v h) b34 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b40 : ¬ v 40 := u3x1 (d18666 v h) (neg2 b24) (neg2 b20)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b281 : ¬ v 281 := u7x0 (d8780 v h) b507 b40 b34 b612 b508 (neg2 b102)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b426 : v 426 := u4x1 (d18768 v h) b425 (neg2 b378) b8
  have b52 : ¬ v 52 := u7x0 (d19804 v h) b437 b60 (neg2 b3) (neg2 b381) (neg2 b39) (neg2 b33)
  exact u2x2 h.g25.c2229 (neg2 b426) b52

theorem d20682 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 93 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b86 : v 86 := u8x0 (d20680 v h) (neg2 b33) b184 b194 b79 (neg2 b3) b35 b6
  have b136 : ¬ v 136 := u7x0 (d20681 v h) (neg2 b33) (neg2 b93) b21 (neg2 b3) b35 (neg2 b9)
  have b137 : ¬ v 137 := u3x0 h.g8.c762 (neg2 b86) b18
  exact u3x3 (d18962 v h) b137 b138 b136

theorem d20683 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 22 ∨ ¬ v 86 ∨ v 33 ∨ ¬ v 93 ∨ ¬ v 68 ∨ v 21 ∨ v 547 ∨ v 575 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b275 : ¬ v 275 := u6x0 (d20489 v h) b17 b33 (neg2 b68) b21 (neg2 b444)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b305 : ¬ v 305 := u6x1 (d10202 v h) b22 b576 b578 b575 (neg2 b93)
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d20684 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u5x0 (d20678 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b2 : v 2 := u5x0 (d20677 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b33 : ¬ v 33 := u6x0 (d20682 v h) (neg2 b93) b21 (neg2 b3) b35 (neg2 b9)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b193 : ¬ v 193 := u16x0 (d15165 v h) (neg2 b9) (neg2 b102) (neg2 b2) b21 b411 b575 b612 b508 (neg2 b379) b576 (neg2 b381) b60 b10 b33 b59
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b88 : ¬ v 88 := u2x1 h.g11.c966 (neg2 b192)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b22 : ¬ v 22 := u3x0 (d18671 v h) (neg2 b38) (neg2 b20)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b17 : v 17 := u10x0 (d20683 v h) b22 (neg2 b86) b33 (neg2 b93) (neg2 b68) b21 b547 b575 (neg2 b444)
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

theorem d20685 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b173 : ¬ v 173 := u5x0 (d20684 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u5x0 (d20678 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b2 : v 2 := u5x0 (d20677 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b575 : ¬ v 575 := u3x0 h.g34.c3050 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b33 : ¬ v 33 := u6x0 (d20682 v h) (neg2 b93) b21 (neg2 b3) b35 (neg2 b9)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b193 : ¬ v 193 := u16x0 (d15165 v h) (neg2 b9) (neg2 b102) (neg2 b2) b21 b411 b575 b612 b508 (neg2 b379) b576 (neg2 b381) b60 b10 b33 b59
  have b13 : v 13 := u9x0 (d14471 v h) b576 (neg2 b381) b508 b21 b575 b59 b33 (neg2 b93)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b37 : v 37 := u10x0 (d20451 v h) b21 b301 b349 (neg2 b86) (neg2 b102) b303 b351 b508 b507
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b40 : ¬ v 40 := u3x1 (d18666 v h) (neg2 b24) (neg2 b20)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b614 : ¬ v 614 := u8x0 (d20487 v h) b40 b39 (neg2 b93) b508 b507 b575 b576
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  exact u5x5 (d10274 v h) (neg2 b275) b33 b614 b612 (neg2 b102)

theorem d20686 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 33 ∨ v 183 ∨ ¬ v 136 ∨ ¬ v 86 ∨ v 69 ∨ ¬ v 2 ∨ v 21 ∨ ¬ v 444 ∨ v 18 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b34 : v 34 := u10x0 (d17840 v h) b12 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b184 : v 184 := u5x1 (d18892 v h) b183 b182 b79 b6
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b243 : v 243 := u3x2 (d18796 v h) (neg2 b100) b21
  exact u11x11 (d17829 v h) (neg2 b100) b283 b331 (neg2 b136) (neg2 b243) (neg2 b444) b21 b18 (neg2 b2) b69 (neg2 b9)

theorem d20687 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b93 : ¬ v 93 := u5x0 (d20685 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b173 : ¬ v 173 := u5x0 (d20684 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u5x0 (d20678 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b2 : v 2 := u5x0 (d20677 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b12 : v 12 := u13x0 (d20686 v h) (neg2 b33) b183 (neg2 b136) (neg2 b86) b69 (neg2 b2) b21 (neg2 b444) b18 b508 (neg2 b3) (neg2 b9)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b194 : v 194 := u5x2 (d18904 v h) b193 b35 b192 b79
  have b102 : ¬ v 102 := u2x1 h.g11.c972 (neg2 b194)
  have b100 : v 100 := u2x1 h.g11.c971 (neg2 b194)
  have b40 : v 40 := u2x1 h.g11.c973 (neg2 b194)
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b334 : ¬ v 334 := u3x0 h.g19.c1746 (neg2 b100) b18
  have b286 : ¬ v 286 := u3x0 h.g15.c1374 (neg2 b100) b18
  have b352 : ¬ v 352 := u3x0 h.g21.c1881 (neg2 b100) b21
  have b304 : ¬ v 304 := u3x0 h.g17.c1509 (neg2 b100) b21
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b37 : v 37 := u10x4 (d18747 v h) b304 (neg2 b95) b301 b349 b21 b352 b508 (neg2 b86) b507
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g1.c109 (neg2 b9) (neg2 b37) (neg2 b40)
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : v 212 := u5x4 (d18735 v h) (neg2 b136) b7 b214 b213
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  exact u9x9 (d17769 v h) (neg2 b86) b285 b333 b334 b286 b283 b331 (neg2 b78) b18

theorem d20688 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 136 ∨ ¬ v 376 ∨ v 576 ∨ v 548 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b281 : v 281 := u6x0 (d5517 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  have b329 : v 329 := u6x0 (d5523 v h) (neg2 b136) b6 b10 (neg2 b9) (neg2 b5)
  exact u7x7 (d15336 v h) (neg2 b329) (neg2 b281) b6 b576 b548 (neg2 b376) b18

theorem d20689 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b173 : ¬ v 173 := u5x0 (d20684 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b5 : ¬ v 5 := u7x0 (d20688 v h) (neg2 b136) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b93 : ¬ v 93 := u5x0 (d20685 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u5x0 (d20678 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : v 2 := u5x0 (d20677 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b177 : v 177 := u5x4 (d18902 v h) b178 b179 (neg2 b58) b5
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  exact u9x9 (d20480 v h) (neg2 b11) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)

theorem d20690 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u5x0 (d20678 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b173 : ¬ v 173 := u5x0 (d20684 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b93 : ¬ v 93 := u5x0 (d20685 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b2 : v 2 := u5x0 (d20677 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b5 : ¬ v 5 := u7x0 (d20688 v h) (neg2 b136) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b243 : v 243 := u5x0 (d20689 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b34 : ¬ v 34 := u15x0 (d20483 v h) (neg2 b95) b193 b178 b301 b349 (neg2 b86) (neg2 b2) b35 b508 b21 b5 (neg2 b58) b79 (neg2 b9)
  have b12 : v 12 := u10x1 (d17840 v h) b34 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b33 : ¬ v 33 := u5x0 (d20687 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b7 : ¬ v 7 := u3x1 (d18729 v h) (neg2 b37) (neg2 b9)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b17 : v 17 := u14x4 (d20664 v h) (neg2 b102) b60 b193 b183 (neg2 b68) b7 (neg2 b2) b34 (neg2 b444) b21 (neg2 b3) b35 (neg2 b9)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b8 : ¬ v 8 := u3x1 (d18668 v h) (neg2 b12) (neg2 b38)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b275 : v 275 := u7x0 (d20506 v h) b11 (neg2 b38) b7 (neg2 b378) (neg2 b380) b59
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  exact u5x5 (d10274 v h) (neg2 b275) b33 b614 b612 (neg2 b102)

theorem d20691 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b2 : v 2 := u5x0 (d20677 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b69 : ¬ v 69 := u5x0 (d20678 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b173 : ¬ v 173 := u5x0 (d20684 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b93 : ¬ v 93 := u5x0 (d20685 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b33 : ¬ v 33 := u5x0 (d20687 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b5 : ¬ v 5 := u7x0 (d20688 v h) (neg2 b136) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b243 : v 243 := u5x0 (d20689 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b34 : ¬ v 34 := u15x0 (d20483 v h) (neg2 b95) b193 b178 b301 b349 (neg2 b86) (neg2 b2) b35 b508 b21 b5 (neg2 b58) b79 (neg2 b9)
  have b12 : v 12 := u10x1 (d17840 v h) b34 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b102 : ¬ v 102 := u5x0 (d20690 v h) b21 (neg2 b3) b35 (neg2 b9)
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b17 : ¬ v 17 := u8x3 (d20165 v h) b102 b252 b257 b81 (neg2 b3) b21 b10
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b258 : v 258 := u5x3 (d18780 v h) b257 b81 b21 b259
  have b263 : v 263 := u5x2 (d18793 v h) b264 b81 b262 b29
  have b275 : ¬ v 275 := u6x0 (d20489 v h) b17 b33 (neg2 b68) b21 (neg2 b444)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b31 : v 31 := u2x1 h.g14.c1246 (neg2 b263)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b100 : v 100 := u19x0 (d20484 v h) (neg2 b23) b17 (neg2 b12) (neg2 b14) b193 b178 (neg2 b86) b35 b508 b21 b5 (neg2 b58) b59 (neg2 b3) b547 b548 (neg2 b20) b79
  have b22 : ¬ v 22 := u4x2 h.g2.c194 (neg2 b12) (neg2 b14) (neg2 b23)
  have b19 : ¬ v 19 := u4x0 h.g3.c325 (neg2 b23) (neg2 b27) (neg2 b31)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  exact u9x9 (d15847 v h) b19 (neg2 b100) (neg2 b86) b22 (neg2 b61) b550 b606 b603 b547

theorem d20692 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u4x0 (d20691 v h) (neg2 b3) b35 (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b33 : v 33 := u7x5 (d15182 v h) b2 b508 (neg2 b379) b60 b10 b373
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b4 : v 4 := u7x3 (d20187 v h) b8 (neg2 b85) b544 b508 (neg2 b58) b10
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b34 : ¬ v 34 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b33)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : ¬ v 102 := u10x0 (d14012 v h) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60
  exact u2x2 (d18795 v h) b243 b102

theorem d20693 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u4x0 (d20692 v h) (neg2 b3) b35 (neg2 b9)
  have b21 : v 21 := u4x0 (d20691 v h) (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b33 : v 33 := u4x0 (d19384 v h) (neg2 b21) b18 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b148 : ¬ v 148 := u2x0 h.g9.c802 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b33) (neg2 b39)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b219 : v 219 := u4x3 (d18863 v h) b218 b217 b8
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b29 : v 29 := u3x1 (d18844 v h) (neg2 b101) b243
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b78 : v 78 := u10x0 (d6592 v h) (neg2 b21) b26 b149 b154 b153 (neg2 b29) (neg2 b61) b148 b18
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20694 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 33 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b68 : v 68 := u4x0 (d20693 v h) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b2 : v 2 := u4x0 (d20692 v h) (neg2 b3) b35 (neg2 b9)
  have b21 : v 21 := u4x0 (d20691 v h) (neg2 b3) b35 (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b103 : ¬ v 103 := u9x0 (d17740 v h) b243 b8 (neg2 b20) (neg2 b21) b615 (neg2 b378) (neg2 b2) (neg2 b9)
  have b104 : ¬ v 104 := u9x0 (d17707 v h) (neg2 b20) b8 b243 (neg2 b21) b619 (neg2 b378) (neg2 b2) (neg2 b9)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b33) (neg2 b34)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b85 : ¬ v 85 := u7x1 (d20187 v h) b8 b544 b4 b508 (neg2 b58) b10
  have b86 : ¬ v 86 := u12x2 (d20504 v h) b243 (neg2 b93) b325 b277 b17 (neg2 b2) b8 (neg2 b21) (neg2 b58) (neg2 b20) (neg2 b9)
  have b147 : ¬ v 147 := u2x0 h.g9.c799 b85
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b25 : v 25 := u13x9 (d20534 v h) b86 b1 b194 (neg2 b2) (neg2 b33) (neg2 b21) b35 b29 (neg2 b58) (neg2 b3) (neg2 b444) (neg2 b9)
  have b78 : v 78 := u5x1 (d18848 v h) b147 b148 b149 b18
  have b26 : ¬ v 26 := u4x1 h.g5.c421 (neg2 b25) (neg2 b33) (neg2 b34)
  have b14 : ¬ v 14 := u8x1 (d19228 v h) (neg2 b25) (neg2 b3) (neg2 b27) b79 b192 b194 (neg2 b33)
  have b87 : ¬ v 87 := u7x0 (d18754 v h) b4 (neg2 b94) b334 b286 (neg2 b78) b26
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  exact u4x4 (d18863 v h) b218 b217 b8 b219

theorem d20695 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 33 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b173 : ¬ v 173 := u5x0 (d20694 v h) (neg2 b33) (neg2 b3) b35 (neg2 b9)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b5 : ¬ v 5 := u7x0 (d20688 v h) (neg2 b136) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b68 : v 68 := u4x0 (d20693 v h) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b2 : v 2 := u4x0 (d20692 v h) (neg2 b3) b35 (neg2 b9)
  have b21 : v 21 := u4x0 (d20691 v h) (neg2 b3) b35 (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b34 : v 34 := u10x4 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b37 b10 b411 b507 b60
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b1 : ¬ v 1 := u4x0 h.g1.c85 (neg2 b2) (neg2 b33) (neg2 b34)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b93 : ¬ v 93 := u12x1 (d20504 v h) b243 (neg2 b86) b325 b277 b17 (neg2 b2) b8 (neg2 b21) (neg2 b58) (neg2 b20) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b11 : ¬ v 11 := u9x0 (d20480 v h) (neg2 b38) (neg2 b102) (neg2 b2) b612 b508 (neg2 b58) b60 (neg2 b9)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b33) (neg2 b38)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b182 : ¬ v 182 := u2x0 h.g10.c939 b12
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b179 : v 179 := u5x1 (d18901 v h) b178 b5 b177 b79
  have b213 : v 213 := u5x3 (d18735 v h) (neg2 b136) b7 b214 b212
  have b184 : v 184 := u5x1 (d18892 v h) b183 b182 b79 b6
  have b218 : v 218 := u4x0 (d18863 v h) b217 b8 b219
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d20696 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 87 ∨ v 303 ∨ v 351 ∨ v 301 ∨ v 349 ∨ v 29 ∨ v 507 ∨ v 37 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b299 : ¬ v 299 := u6x0 (d18921 v h) (neg2 b87) b301 b29 b303 b304
  have b347 : ¬ v 347 := u6x0 (d18916 v h) (neg2 b87) b29 b352 b349 b351
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d20698 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 87 ∨ v 303 ∨ v 351 ∨ v 301 ∨ v 349 ∨ v 29 ∨ v 507 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b352 : ¬ v 352 := u3x0 h.g21.c1882 (neg2 b101) b29
  have b304 : ¬ v 304 := u3x0 h.g17.c1510 (neg2 b101) b29
  have b347 : ¬ v 347 := u6x0 (d18916 v h) (neg2 b87) b29 b352 b349 b351
  have b299 : ¬ v 299 := u6x0 (d18921 v h) (neg2 b87) b301 b29 b303 b304
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d20699 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b68 : v 68 := u4x0 (d20693 v h) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b2 : v 2 := u4x0 (d20692 v h) (neg2 b3) b35 (neg2 b9)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b21 : v 21 := u4x0 (d20691 v h) (neg2 b3) b35 (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b8 : ¬ v 8 := u3x0 (d18658 v h) (neg2 b33) (neg2 b3)
  have b17 : ¬ v 17 := u3x1 (d18721 v h) (neg2 b33) (neg2 b20)
  have b173 : ¬ v 173 := u5x0 (d20694 v h) (neg2 b33) (neg2 b3) b35 (neg2 b9)
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b243 : v 243 := u5x0 (d20695 v h) (neg2 b33) (neg2 b3) b35 (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b97 : ¬ v 97 := u9x0 (d17752 v h) (neg2 b243) b8 (neg2 b20) (neg2 b21) b591 (neg2 b378) (neg2 b2) (neg2 b9)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b101 : ¬ v 101 := u9x0 (d20698 v h) (neg2 b87) b303 b351 b301 b349 b29 b507 b508
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b217 : v 217 := u4x1 (d18863 v h) b218 b8 b219
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b1 : ¬ v 1 := u4x0 h.g0.c5 (neg2 b11) (neg2 b3) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b33)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b194 : v 194 := u5x2 (d18904 v h) b193 b35 b192 b79
  have b100 : v 100 := u2x1 h.g11.c971 (neg2 b194)
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b323 : ¬ v 323 := u6x1 (d18787 v h) b325 b17 (neg2 b86) b327 b328
  exact u12x12 (d17753 v h) b323 b280 (neg2 b86) (neg2 b243) b277 b17 b7 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378)

theorem d20702 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 310 ∨ v 358 ∨ ¬ v 100 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 14 ∨ ¬ v 78 ∨ v 252 ∨ v 247 ∨ ¬ v 86 ∨ v 33 ∨ ¬ v 68 ∨ v 7 ∨ ¬ v 21 ∨ v 584 ∨ v 612 ∨ ¬ v 444 ∨ v 18 ∨ v 508 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b31)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b614 : ¬ v 614 := u5x0 (d20515 v h) b33 b508 b37 (neg2 b58)
  have b102 : ¬ v 102 := u9x8 (d12207 v h) b614 b373 (neg2 b378) b7 b37 b33 b612 b508
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b19 : v 19 := u17x12 (d20511 v h) b17 b33 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b612 b508 b584 (neg2 b21) (neg2 b58) (neg2 b444) b18
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b65 : ¬ v 65 := u3x0 (d17518 v h) (neg2 b19) (neg2 b444)
  have b23 : ¬ v 23 := u4x1 h.g3.c325 (neg2 b19) (neg2 b27) (neg2 b31)
  have b1 : v 1 := u14x6 (d17746 v h) b327 (neg2 b86) b328 b280 b25 (neg2 b243) b17 b7 (neg2 b20) (neg2 b21) (neg2 b58) b59 (neg2 b378)
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b311 : ¬ v 311 := u5x1 (d18852 v h) b316 b23 b313 (neg2 b86)
  have b359 : ¬ v 359 := u5x0 (d18928 v h) b364 b23 b361 (neg2 b86)
  exact u10x10 (d18082 v h) b65 b307 b355 b359 b311 b310 b358 b548 (neg2 b86) (neg2 b58)

theorem d20703 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 22 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 14 ∨ ¬ v 78 ∨ v 252 ∨ v 247 ∨ ¬ v 86 ∨ v 33 ∨ ¬ v 68 ∨ v 7 ∨ ¬ v 21 ∨ v 584 ∨ v 612 ∨ ¬ v 444 ∨ v 18 ∨ v 508 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b603 : ¬ v 603 := u3x0 h.g38.c3347 (neg2 b376) b18
  have b547 : ¬ v 547 := u3x0 h.g31.c2753 (neg2 b376) b18
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b100 : v 100 := u2x1 h.g11.c971 (neg2 b194)
  have b40 : v 40 := u2x1 h.g11.c973 (neg2 b194)
  have b358 : ¬ v 358 := u3x0 h.g21.c1927 (neg2 b100) b22
  have b310 : ¬ v 310 := u3x0 h.g17.c1555 (neg2 b100) b22
  have b24 : ¬ v 24 := u3x0 (d18666 v h) (neg2 b40) (neg2 b20)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b17 : v 17 := u21x0 (d20702 v h) b310 b358 (neg2 b100) (neg2 b11) (neg2 b31) (neg2 b14) (neg2 b78) b252 b247 (neg2 b86) b33 (neg2 b68) b7 (neg2 b21) b584 b612 (neg2 b444) b18 b508 (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b606 : ¬ v 606 := u3x0 h.g38.c3372 (neg2 b329) b18
  have b305 : v 305 := u5x0 (d10143 v h) (neg2 b86) b548 b547 b550
  exact u6x6 (d10259 v h) b22 (neg2 b305) (neg2 b100) b604 b603 b606

theorem d20704 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 552 ∨ v 25 ∨ v 5 ∨ v 33 ∨ v 29 ∨ v 507 ∨ ¬ v 378 ∨ ¬ v 377 ∨ v 7 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b65 : ¬ v 65 := u3x0 (d17518 v h) (neg2 b19) (neg2 b444)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b608 : ¬ v 608 := u2x0 (d18661 v h) b28
  have b275 : ¬ v 275 := u8x0 (d20529 v h) b608 b552 b580 b33 b29 b507 b25
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  have b390 : v 390 := u5x2 (d9717 v h) (neg2 b61) (neg2 b377) b5 b389
  have b394 : v 394 := u4x0 (d18801 v h) b393 (neg2 b378) b7
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b52 : v 52 := u2x1 h.g23.c2103 (neg2 b394)
  exact u4x4 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b51) (neg2 b52)

theorem d20705 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u4x0 (d20629 v h) (neg2 b3) b35 (neg2 b9)
  have b18 : ¬ v 18 := u4x0 (d20667 v h) (neg2 b3) b35 (neg2 b9)
  have b444 : v 444 := u4x0 (d20676 v h) (neg2 b3) b35 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b21 : v 21 := u4x0 (d20691 v h) (neg2 b3) b35 (neg2 b9)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b2 : v 2 := u4x0 (d20692 v h) (neg2 b3) b35 (neg2 b9)
  have b68 : v 68 := u4x0 (d20693 v h) (neg2 b3) b35 (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b29 : ¬ v 29 := u9x0 (d20679 v h) (neg2 b58) (neg2 b379) (neg2 b27) b60 b576 b548 b18 (neg2 b9)
  have b33 : ¬ v 33 := u4x0 (d20699 v h) (neg2 b3) b35 (neg2 b9)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b614 : ¬ v 614 := u5x0 (d20515 v h) b33 b508 b37 (neg2 b58)
  have b102 : ¬ v 102 := u9x8 (d12207 v h) b614 b373 (neg2 b378) b7 b37 b33 b612 b508
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b264 : ¬ v 264 := u2x0 h.g14.c1247 b102
  have b243 : v 243 := u2x0 (d18795 v h) b102
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b172 : v 172 := u2x0 (d18831 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b207 : v 207 := u3x2 (d19924 v h) b29 b208
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b136 : v 136 := u3x2 (d18909 v h) b137 b18
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b247 : ¬ v 247 := u2x0 h.g13.c1199 b88
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b5 : ¬ v 5 := u7x0 (d20688 v h) (neg2 b136) (neg2 b376) b576 b548 b18 (neg2 b9)
  have b253 : v 253 := u5x3 (d18947 v h) b252 (neg2 b78) b10 b254
  have b263 : v 263 := u5x2 (d18793 v h) b264 b81 b262 b29
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b31 : v 31 := u2x1 h.g14.c1246 (neg2 b263)
  have b101 : ¬ v 101 := u9x0 (d20698 v h) (neg2 b87) b303 b351 b301 b349 b29 b507 b508
  have b25 : ¬ v 25 := u4x2 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b31)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b212 : v 212 := u4x3 (d18868 v h) b213 b7 b214
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b194 : ¬ v 194 := u19x0 (d20703 v h) b22 (neg2 b11) (neg2 b31) (neg2 b14) (neg2 b78) b252 b247 (neg2 b86) b33 (neg2 b68) b7 (neg2 b21) b584 b612 (neg2 b444) b18 b508 (neg2 b3)
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b34 : ¬ v 34 := u4x2 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b38)
  have b19 : ¬ v 19 := u11x0 (d20704 v h) b552 b25 b5 b33 b29 b507 (neg2 b378) (neg2 b377) b7 (neg2 b444)
  have b17 : v 17 := u17x0 (d20511 v h) b33 b252 b247 (neg2 b86) (neg2 b68) (neg2 b243) b254 b249 b612 b508 b584 b19 (neg2 b21) (neg2 b58) (neg2 b444) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b586 : ¬ v 586 := u3x0 h.g36.c3157 (neg2 b329) b34
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u7x7 (d15372 v h) b35 b37 (neg2 b299) b614 b586 (neg2 b61) b583

theorem d20706 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 3 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr z))
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : v 69 := u3x1 (d18806 v h) b68 b70
  have b85 : ¬ v 85 := u3x0 (d19088 v h) b3 b68
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  exact u2x2 h.g8.c760 (neg2 b137) b85

theorem d20707 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 33 ∨ v 310 ∨ v 358 ∨ v 544 ∨ ¬ v 18 ∨ v 159 ∨ v 158 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 78 ∨ ¬ v 68 ∨ v 543 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d20708 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 192 ∨ ¬ v 26 ∨ v 15 ∨ v 2 ∨ v 544 ∨ v 60 ∨ ¬ v 18 ∨ v 21 ∨ v 3 ∨ v 35 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b193 : v 193 := u5x0 (d18904 v h) b35 b194 b192 b79
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b38 : ¬ v 38 := u4x2 h.g3.c250 (neg2 b12) (neg2 b14) (neg2 b39)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b34 : v 34 := u5x3 (d18849 v h) b78 b157 b158 b159
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b34) (neg2 b39)
  have b323 : v 323 := u10x0 (d20099 v h) b15 (neg2 b102) (neg2 b93) b2 (neg2 b26) b20 b59 (neg2 b58) (neg2 b18)
  exact u7x7 (d18341 v h) (neg2 b323) b4 b544 b60 (neg2 b85) b3 b543

theorem d20709 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 15 ∨ v 2 ∨ v 544 ∨ v 60 ∨ v 208 ∨ ¬ v 18 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : v 26 := u5x0 (d18841 v h) b78 b154 b152 b153
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b79 : v 79 := u12x0 (d20708 v h) b192 (neg2 b26) b15 b2 b544 b60 (neg2 b18) b21 b3 b35 b6
  have b19 : v 19 := u7x2 (d18764 v h) (neg2 b79) (neg2 b93) b340 b292 b6 (neg2 b85)
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u11x3 (d18034 v h) (neg2 b13) (neg2 b22) (neg2 b79) (neg2 b11) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b575 (neg2 b9)
  exact u4x4 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12) (neg2 b14)

theorem d20710 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 508 ∨ v 60 ∨ v 208 ∨ ¬ v 18 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b86 : v 86 := u10x0 (d20709 v h) b15 b2 b544 b60 b208 (neg2 b18) b21 b35 (neg2 b9)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b259 : v 259 := u5x4 (d18780 v h) b257 b81 b21 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b323 : v 323 := u7x0 (d20086 v h) (neg2 b24) b15 b2 b59 (neg2 b58) (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  exact u7x7 (d18341 v h) (neg2 b323) b4 b544 b60 (neg2 b85) b3 b543

theorem d20711 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b2 : v 2 := u8x0 (d20710 v h) (neg2 b508) b60 b208 (neg2 b18) b21 b35 (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : v 27 := u6x2 (d20635 v h) b26 b608 (neg2 b101) b444 b6
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20712 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u7x0 (d20711 v h) b60 b444 (neg2 b18) b21 b35 (neg2 b9)
  have b287 : ¬ v 287 := u7x0 (d20672 v h) b60 b507 b411 b508 b35 (neg2 b9)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d20713 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 30 ∨ ¬ v 11 ∨ v 2 ∨ ¬ v 60 ∨ ¬ v 101 ∨ ¬ v 18 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b323 : v 323 := u8x0 (d20103 v h) b2 (neg2 b34) b20 (neg2 b63) b59 (neg2 b58) (neg2 b9)
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b275 : ¬ v 275 := u6x1 (d17363 v h) b3 b138 b546 b414 b411
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b12 : v 12 := u3x2 h.g24.c2187 (neg2 b413) (neg2 b305)
  have b610 : v 610 := u6x2 (d10267 v h) b30 (neg2 b305) b608 (neg2 b101) b607
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b365 : v 365 := u2x1 h.g38.c3411 (neg2 b610)
  exact u3x3 h.g23.c2071 (neg2 b375) (neg2 b365) b15

theorem d20714 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 508 ∨ v 544 ∨ v 310 ∨ v 358 ∨ ¬ v 11 ∨ v 444 ∨ ¬ v 18 ∨ v 340 ∨ v 292 ∨ v 21 ∨ v 3 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b19 : v 19 := u7x2 (d18764 v h) (neg2 b79) (neg2 b93) b340 b292 b6 (neg2 b85)
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b33 : ¬ v 33 := u13x1 (d20707 v h) (neg2 b79) b310 b358 b544 (neg2 b18) b159 b158 (neg2 b93) (neg2 b85) b78 (neg2 b68) b543
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  exact u7x7 (d17801 v h) b33 b5 b508 b444 b21 (neg2 b58) b443

theorem d20715 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 79 ∨ v 508 ∨ v 187 ∨ ¬ v 26 ∨ v 444 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 93 ∨ v 507 ∨ v 575 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b65 : ¬ v 65 := u2x1 (d18708 v h) b31
  have b27 : v 27 := u5x3 (d18903 v h) b189 b187 b79 b188
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  exact u9x9 (d13753 v h) b575 b21 b508 b576 b19 b443 b444 b507 (neg2 b93)

theorem d20716 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 18 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b60 : v 60 := u6x0 (d20712 v h) b444 (neg2 b18) b21 b35 (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b508 : ¬ v 508 := u9x0 (d20713 v h) b30 (neg2 b11) b2 (neg2 b60) (neg2 b101) (neg2 b18) b35 (neg2 b9)
  have b79 : ¬ v 79 := u13x0 (d20714 v h) b508 b544 b310 b358 (neg2 b11) b444 (neg2 b18) b340 b292 b21 b3 b6
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : v 31 := u12x0 (d20715 v h) b79 b508 b187 (neg2 b26) b444 (neg2 b18) b21 (neg2 b93) b507 b575 b443
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b4 : ¬ v 4 := u4x0 h.g2.c208 (neg2 b14) (neg2 b26) (neg2 b31)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b8 : v 8 := u7x0 (d20187 v h) (neg2 b85) b544 b4 b508 (neg2 b58) b10
  have b39 : ¬ v 39 := u3x0 (d18678 v h) (neg2 b14) (neg2 b8)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b192 : v 192 := u5x3 (d18904 v h) b193 b35 b194 b79
  have b86 : v 86 := u2x1 h.g11.c965 (neg2 b192)
  have b576 : v 576 := u9x6 (d18032 v h) (neg2 b86) b23 b364 b316 b361 b313 (neg2 b93) b575
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b20 : v 20 := u2x1 (d18705 v h) (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b17 : v 17 := u17x5 (d20146 v h) b208 b144 (neg2 b65) (neg2 b102) b63 (neg2 b20) (neg2 b85) (neg2 b60) b2 b508 b59 b3 (neg2 b58) b444 (neg2 b18) (neg2 b9)
  exact u7x7 (d19288 v h) b63 b21 (neg2 b376) (neg2 b17) (neg2 b18) b444 (neg2 b20)

theorem d20717 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b444 : v 444 := u5x0 (d20716 v h) (neg2 b18) b21 b35 (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u2x0 (d18691 v h) (neg2 b444)
  have b508 : ¬ v 508 := u6x0 (d20041 v h) b3 (neg2 b444) b70 (neg2 b18) (neg2 b9)
  have b7 : v 7 := u6x2 (d20663 v h) (neg2 b93) (neg2 b68) (neg2 b444) b21 (neg2 b18)
  have b19 : v 19 := u8x5 (d6313 v h) b21 b136 b507 (neg2 b444) b6 (neg2 b18) b10
  have b27 : v 27 := u2x0 (d18714 v h) (neg2 b61)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18729 v h) (neg2 b7) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : v 60 := u10x9 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507
  exact u2x2 (d18655 v h) b26 (neg2 b60)

theorem d20718 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b18 : ¬ v 18 := u4x0 (d20717 v h) b21 b35 (neg2 b9)
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b254 : v 254 := u5x3 (d18782 v h) b252 b81 b10 b253
  have b2 : ¬ v 2 := u12x0 (d20618 v h) (neg2 b102) (neg2 b85) b18 b21 (neg2 b379) (neg2 b376) b61 b612 (neg2 b63) b35 (neg2 b9)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b19 : v 19 := u7x0 (d20326 v h) (neg2 b63) b576 b2 b444 b18 b10
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  have b13 : v 13 := u10x0 (d20316 v h) (neg2 b16) b544 b5 (neg2 b101) b243 (neg2 b29) b2 b18 (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b27 : v 27 := u10x5 (d18055 v h) b23 b31 b608 b576 (neg2 b101) (neg2 b93) b444 (neg2 b58) b443
  have b60 : v 60 := u9x4 (d20679 v h) (neg2 b29) (neg2 b58) (neg2 b379) (neg2 b27) b576 b548 b18 (neg2 b9)
  have b323 : v 323 := u7x0 (d20050 v h) b2 (neg2 b60) (neg2 b58) b59 (neg2 b27) b5
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b413 : v 413 := u5x3 (d10426 v h) (neg2 b63) b10 b414 b411
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b578 : v 578 := u6x3 (d10200 v h) (neg2 b281) b18 b576 b575 (neg2 b93)
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d20719 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 60 ∨ v 508 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b509 : v 509 := u5x2 (d10121 v h) b35 (neg2 b335) b508 b507
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u3x3 h.g24.c2186 (neg2 b413) (neg2 b299) b10

theorem d20720 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b508 : ¬ v 508 := u4x0 (d20718 v h) b21 b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b18 : ¬ v 18 := u4x0 (d20717 v h) b21 b35 (neg2 b9)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b287 : ¬ v 287 := u7x0 (d20672 v h) b60 b507 b411 b508 b35 (neg2 b9)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b335 : ¬ v 335 := u5x0 (d20719 v h) b60 b508 b35 (neg2 b9)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b20 : v 20 := u4x2 (d18769 v h) b457 b458 (neg2 b378)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b34 : v 34 := u8x0 (d19594 v h) b149 b159 b18 b148 b78 (neg2 b20) b158
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b8 : ¬ v 8 := u3x2 (d18678 v h) (neg2 b39) (neg2 b14)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b34) (neg2 b39)
  exact u8x8 (d19760 v h) b4 (neg2 b85) b508 b507 b60 (neg2 b379) b8 b10

theorem d20721 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 (d8449 v h) b3
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b18 : ¬ v 18 := u4x0 (d20717 v h) b21 b35 (neg2 b9)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b508 : ¬ v 508 := u4x0 (d20718 v h) b21 b35 (neg2 b9)
  have b60 : v 60 := u4x0 (d20720 v h) b21 b35 (neg2 b9)
  have b444 : ¬ v 444 := u3x0 h.g26.c2302 (neg2 b60) b18
  have b576 : ¬ v 576 := u3x0 h.g35.c3059 (neg2 b60) b18
  have b2 : ¬ v 2 := u5x1 (d20454 v h) (neg2 b60) b444 b18 (neg2 b9)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b19 : v 19 := u9x4 (d13753 v h) b575 b21 b508 b576 b443 b444 b507 (neg2 b93)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b29 : v 29 := u3x0 (d19924 v h) b208 b207
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c44 (neg2 b11) (neg2 b19) (neg2 b22)
  have b64 : ¬ v 64 := u2x1 (d18709 v h) b30
  have b178 : v 178 := u5x0 (d18902 v h) b179 (neg2 b58) b5 b177
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b299 : ¬ v 299 := u8x0 (d12128 v h) b576 b444 b575 b443 b23 b21 (neg2 b93)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  have b287 : ¬ v 287 := u6x1 (d10141 v h) b6 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d20722 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 18 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b21 : v 21 := u3x0 (d20721 v h) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b444 : ¬ v 444 := u6x2 (d20041 v h) (neg2 b508) b3 b70 (neg2 b18) (neg2 b9)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b60 : ¬ v 60 := u2x1 (d18655 v h) b26
  have b27 : v 27 := u6x2 (d20635 v h) b26 b608 (neg2 b101) b444 b6
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20723 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 18 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b508 : ¬ v 508 := u4x0 (d20722 v h) (neg2 b18) b35 (neg2 b9)
  have b21 : v 21 := u3x0 (d20721 v h) b35 (neg2 b9)
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b69 : ¬ v 69 := u3x0 h.g7.c623 (neg2 b85) b3
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b287 : ¬ v 287 := u7x0 (d20672 v h) b60 b507 b411 b508 b35 (neg2 b9)
  have b335 : ¬ v 335 := u5x0 (d20719 v h) b60 b508 b35 (neg2 b9)
  have b457 : ¬ v 457 := u2x0 h.g26.c2350 b287
  have b465 : ¬ v 465 := u2x0 h.g27.c2372 b287
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b466 : ¬ v 466 := u2x0 h.g27.c2375 b335
  have b20 : v 20 := u4x2 (d18769 v h) b457 b458 (neg2 b378)
  have b61 : v 61 := u5x0 (d9940 v h) (neg2 b380) b22 b466 b465
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b37 : ¬ v 37 := u3x0 (d18667 v h) (neg2 b21) (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d20724 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : v 21 := u3x0 (d20721 v h) b35 (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u4x0 (d20722 v h) (neg2 b18) b35 (neg2 b9)
  have b60 : v 60 := u4x0 (d20723 v h) (neg2 b18) b35 (neg2 b9)
  have b26 : v 26 := u2x0 (d18655 v h) (neg2 b60)
  have b29 : ¬ v 29 := u4x3 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b26)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b444 : v 444 := u4x3 (d18765 v h) (neg2 b173) (neg2 b208) b443
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b17 : ¬ v 17 := u7x0 (d20042 v h) b508 b3 (neg2 b444) b70 (neg2 b18) b10
  have b275 : v 275 := u8x0 (d16438 v h) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  exact u6x6 (d16281 v h) b17 b576 b548 (neg2 b275) (neg2 b323) (neg2 b68)

theorem d20725 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b21 : v 21 := u3x0 (d20721 v h) b35 (neg2 b9)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b18 : ¬ v 18 := u3x0 (d20724 v h) b35 (neg2 b9)
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b2 : v 2 := u5x0 (d18937 v h) b78 b143 b142 b144
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b26 : v 26 := u8x3 (d19130 v h) (neg2 b21) b78 b148 b153 b99 (neg2 b29) b18
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d20726 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b3 : ¬ v 3 := u3x0 (d20705 v h) b35 (neg2 b9)
  have b68 : v 68 := u3x0 (d20706 v h) b3 b138
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u3x0 (d18962 v h) b138 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b172 : ¬ v 172 := u3x0 h.g10.c900 (neg2 b85) b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b21 : v 21 := u3x0 (d20721 v h) b35 (neg2 b9)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b18 : ¬ v 18 := u3x0 (d20724 v h) b35 (neg2 b9)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b147 : v 147 := u5x0 (d18848 v h) b78 b148 b149 b18
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b2 : v 2 := u5x0 (d18937 v h) b78 b143 b142 b144
  have b29 : ¬ v 29 := u3x0 (d20725 v h) b35 (neg2 b9)
  have b208 : v 208 := u3x1 (d19924 v h) b29 b207
  have b101 : ¬ v 101 := u3x0 (d18844 v h) b29 b243
  have b444 : v 444 := u4x3 (d18765 v h) (neg2 b173) (neg2 b208) b443
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b34 : v 34 := u8x0 (d19594 v h) b149 b159 b18 b148 b78 (neg2 b20) b158
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b213 : v 213 := u5x0 (d18869 v h) b7 (neg2 b58) b214 b212
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  exact u4x4 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34) (neg2 b39)

theorem d20727 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 102 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b34 : v 34 := u9x2 (d20586 v h) (neg2 b27) (neg2 b102) b60 (neg2 b58) (neg2 b377) (neg2 b29) b612 (neg2 b9)
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d20728 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 292 ∨ v 340 ∨ v 78 ∨ v 310 ∨ v 358 ∨ v 159 ∨ v 158 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 543 ∨ v 544 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b19 : v 19 := u7x2 (d18764 v h) (neg2 b79) (neg2 b93) b340 b292 b6 (neg2 b85)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g4.c352 (neg2 b19) (neg2 b22) (neg2 b35)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d20729 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 78 ∨ v 20 ∨ ¬ v 11 ∨ ¬ v 102 ∨ v 2 ∨ v 576 ∨ v 444 ∨ v 608 ∨ v 612 ∨ ¬ v 63 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b13 : ¬ v 13 := u10x0 (d20091 v h) (neg2 b101) (neg2 b93) b576 (neg2 b29) b608 (neg2 b58) b444 (neg2 b5) (neg2 b9)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b34 : v 34 := u5x3 (d18849 v h) b78 b157 b158 b159
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b17 : ¬ v 17 := u14x4 (d20161 v h) (neg2 b34) b13 (neg2 b102) (neg2 b93) b20 b59 b576 b612 (neg2 b63) b2 (neg2 b58) (neg2 b18) (neg2 b9)
  exact u5x5 (d20243 v h) b20 b17 b19 (neg2 b58) b444

theorem d20730 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 20 ∨ v 189 ∨ v 184 ∨ v 179 ∨ v 2 ∨ ¬ v 3 ∨ v 60 ∨ v 576 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b26 : v 26 := u5x0 (d18841 v h) b78 b154 b152 b153
  have b27 : ¬ v 27 := u7x0 (d20727 v h) (neg2 b26) (neg2 b102) (neg2 b58) b60 (neg2 b508) (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b79 : ¬ v 79 := u14x0 (d20728 v h) b292 b340 b78 b310 b358 b159 b158 (neg2 b93) (neg2 b85) b543 b544 (neg2 b18) (neg2 b9)
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b183 : v 183 := u5x0 (d18892 v h) b184 b182 b79 b6
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b4 : ¬ v 4 := u4x0 h.g2.c208 (neg2 b14) (neg2 b26) (neg2 b31)
  have b5 : ¬ v 5 := u13x0 (d20729 v h) b78 b20 (neg2 b11) (neg2 b102) b2 b576 b444 b608 b612 (neg2 b63) (neg2 b18) (neg2 b9)
  have b19 : v 19 := u11x4 (d20359 v h) b27 (neg2 b101) (neg2 b29) b79 b5 b20 (neg2 b58) b444 b443 (neg2 b9)
  have b86 : v 86 := u9x0 (d20385 v h) b79 b27 b179 b189 (neg2 b29) b5 (neg2 b58) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b224 : v 224 := u4x0 (d18864 v h) b223 b222 b20
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b22 : ¬ v 22 := u4x1 h.g4.c352 (neg2 b19) (neg2 b35) (neg2 b38)
  have b17 : v 17 := u9x1 (d18246 v h) b23 b22 (neg2 b86) (neg2 b93) b20 (neg2 b58) b443 b444
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b329 : ¬ v 329 := u9x0 (d18051 v h) b16 b34 b612 b4 b544 (neg2 b102) (neg2 b85) b543
  exact u8x8 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60

theorem d20731 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 2 ∨ v 60 ∨ v 444 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b27 : v 27 := u6x2 (d20635 v h) b26 b608 (neg2 b101) b444 b6
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20732 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 24 ∨ v 34 ∨ ¬ v 19 ∨ ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 382 ∨ v 543 ∨ ¬ v 377 ∨ ¬ v 3 ∨ v 60 ∨ v 544 ∨ v 612 ∨ ¬ v 18 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b329 : ¬ v 329 := u9x0 (d18051 v h) b16 b34 b612 b4 b544 (neg2 b102) (neg2 b85) b543
  exact u8x8 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60

theorem d20733 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 27 ∨ ¬ v 26 ∨ v 187 ∨ v 189 ∨ ¬ v 93 ∨ v 59 ∨ ¬ v 68 ∨ v 576 ∨ v 444 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b188 : v 188 := u5x4 (d18903 v h) b189 b187 b79 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  have b323 : ¬ v 323 := u4x1 (d10440 v h) b17 b445 b444
  exact u2x2 h.g24.c2134 (neg2 b406) b323

theorem d20734 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 189 ∨ v 184 ∨ v 179 ∨ v 2 ∨ ¬ v 3 ∨ v 60 ∨ v 576 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b26 : v 26 := u7x0 (d20731 v h) b2 b60 b444 (neg2 b29) b608 (neg2 b9)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b27 : ¬ v 27 := u7x0 (d20727 v h) (neg2 b26) (neg2 b102) (neg2 b58) b60 (neg2 b508) (neg2 b9)
  have b17 : v 17 := u13x0 (d20733 v h) b27 (neg2 b26) b187 b189 (neg2 b93) b59 (neg2 b68) b576 b444 (neg2 b29) (neg2 b18) (neg2 b9)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b20 : v 20 := u13x1 (d20730 v h) b78 b189 b184 b179 b2 (neg2 b3) b60 b576 b444 (neg2 b508) (neg2 b18) (neg2 b9)
  have b34 : ¬ v 34 := u3x0 (d18683 v h) (neg2 b20) (neg2 b18)
  have b5 : v 5 := u14x11 (d18387 v h) (neg2 b3) (neg2 b17) (neg2 b85) b60 b612 b81 (neg2 b20) (neg2 b102) (neg2 b58) b59 (neg2 b378) b444 (neg2 b18)
  have b157 : v 157 := u5x1 (d18849 v h) b78 b158 b34 b159
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d20735 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 3 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 18 ∨ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b612 : ¬ v 612 := u2x0 (d19073 v h) (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b69 : ¬ v 69 := u3x0 (d11352 v h) b138 b2
  have b68 : v 68 := u3x0 (d18806 v h) b69 b70
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b100 : ¬ v 100 := u3x0 (d18796 v h) b21 b243
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b142 : v 142 := u5x1 (d18214 v h) b2 b143 b144 b69
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b26 : v 26 := u7x0 (d20731 v h) b2 b60 b444 (neg2 b29) b608 (neg2 b9)
  have b27 : ¬ v 27 := u7x0 (d20727 v h) (neg2 b26) (neg2 b102) (neg2 b58) b60 (neg2 b508) (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b17 : v 17 := u13x0 (d20733 v h) b27 (neg2 b26) b187 b189 (neg2 b93) b59 (neg2 b68) b576 b444 (neg2 b29) (neg2 b18) (neg2 b9)
  have b78 : v 78 := u12x0 (d20734 v h) b189 b184 b179 b2 (neg2 b3) b60 b576 b444 (neg2 b508) (neg2 b18) (neg2 b9)
  have b19 : v 19 := u8x3 (d18746 v h) (neg2 b78) b340 b444 b292 (neg2 b85) (neg2 b93) b6
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b24 : ¬ v 24 := u15x1 (d20732 v h) (neg2 b17) b34 (neg2 b19) (neg2 b102) (neg2 b85) (neg2 b382) b543 (neg2 b377) (neg2 b3) b60 b544 b612 (neg2 b18) b6
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  exact u5x5 (d18780 v h) b257 b81 b21 b258 b259

theorem d20736 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 11 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 576 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b27 : v 27 := u4x0 (d20631 v h) (neg2 b69) b444 (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b19 : ¬ v 19 := u4x1 h.g4.c344 (neg2 b18) (neg2 b34) (neg2 b35)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b59 : v 59 := u13x3 (d20037 v h) b576 (neg2 b508) b11 (neg2 b102) (neg2 b93) b17 (neg2 b84) (neg2 b27) b443 b444 b19 b5
  have b373 : ¬ v 373 := u2x0 (d18693 v h) b7
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b377 : v 377 := u3x0 (d11995 v h) b10 (neg2 b59)
  exact u5x5 (d10304 v h) b5 (neg2 b377) b374 b375 b373

theorem d20737 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 101 ∨ ¬ v 27 ∨ v 26 ∨ v 60 ∨ ¬ v 508 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b608 : ¬ v 608 := u2x0 (d18454 v h) (neg2 b508)
  have b377 : v 377 := u2x0 h.g26.c2277 (neg2 b78)
  have b379 : v 379 := u2x0 h.g29.c2529 (neg2 b78)
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20738 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 2 ∨ v 60 ∨ v 576 ∨ v 444 ∨ ¬ v 508 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u2x1 (d18726 v h) (neg2 b63)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b443 : ¬ v 443 := u2x0 (d20040 v h) b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b35 : v 35 := u2x0 (d20726 v h) (neg2 b9)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b27 : v 27 := u4x0 (d20631 v h) (neg2 b69) b444 (neg2 b9)
  have b243 : ¬ v 243 := u5x2 (d10492 v h) b443 b444 (neg2 b508) (neg2 b173)
  have b208 : ¬ v 208 := u4x1 (d18765 v h) (neg2 b173) b443 b444
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b102 : v 102 := u2x1 (d18795 v h) b243
  have b99 : ¬ v 99 := u3x0 (d18847 v h) b243 b10
  have b101 : v 101 := u3x0 (d18930 v h) b208 b207
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b78 : ¬ v 78 := u7x0 (d20737 v h) (neg2 b101) (neg2 b27) b26 b60 (neg2 b508) (neg2 b9)
  have b152 : v 152 := u5x3 (d18841 v h) b26 b78 b154 b153
  have b34 : v 34 := u8x3 (d19602 v h) b26 b92 b78 b159 b154 (neg2 b27) (neg2 b35)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b11 : v 11 := u9x1 (d20736 v h) (neg2 b34) (neg2 b69) (neg2 b2) b576 b444 (neg2 b508) (neg2 b18) (neg2 b9)
  exact u4x4 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29) (neg2 b30)

theorem d20739 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 26 ∨ v 60 ∨ v 444 ∨ ¬ v 29 ∨ v 608 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d20546 v h) (neg2 b9)
  have b27 : v 27 := u6x2 (d20635 v h) b26 b608 (neg2 b101) b444 b6
  exact u9x9 (d20632 v h) (neg2 b377) b608 (neg2 b27) (neg2 b379) b26 (neg2 b101) (neg2 b29) b60 (neg2 b9)

theorem d20740 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 212 ∨ v 222 ∨ v 101 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u3x1 (d18683 v h) (neg2 b34) (neg2 b18)
  have b7 : ¬ v 7 := u3x1 (d18653 v h) (neg2 b34) (neg2 b2)
  exact u7x7 (d19084 v h) b7 (neg2 b2) b222 b101 b212 (neg2 b18) b20

end Cached8101.AsymSevenEight
