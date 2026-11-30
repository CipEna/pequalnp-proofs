import PEqualNP.Research.L_meta_8101.L_meta_8101_AnchorInput

namespace Cached8101.SixAnchor

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d535 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 49 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u3x0 h.g2.c401 (neg2 b49) (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c410 (neg2 b49) (neg2 b50)
  exact u4x4 h.g1.c256 (neg2 b19) (neg2 b20) (neg2 b37) (neg2 b38)

theorem d537 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 46 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 h.g1.c337 (neg2 b44) b50
  have b2 : v 2 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c82 (neg2 b2) (neg2 b7) (neg2 b38) (neg2 b40)

theorem d539 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 44 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 h.g1.c335 b49 (neg2 b46)
  have b2 : v 2 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c82 (neg2 b2) (neg2 b7) (neg2 b38) (neg2 b40)

theorem d542 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 21 ∨ v 46 ∨ ¬ v 39 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : ¬ v 19 := u4x0 h.g1.c257 (neg2 b21) (neg2 b37) (neg2 b39)
  have b23 : v 23 := u3x1 h.g2.c403 b19 b46
  have b25 : ¬ v 25 := u4x0 h.g1.c287 (neg2 b27) (neg2 b37) (neg2 b39)
  have b29 : ¬ v 29 := u4x3 h.g1.c236 (neg2 b21) (neg2 b23) (neg2 b27)
  exact u3x3 h.g2.c430 b25 b29 b46

theorem d543 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 35 ∨ ¬ v 44 ∨ v 46 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u4x1 (d535 v h) (neg2 b50) (neg2 b38) (neg2 b37)
  have b3 : v 3 := u3x0 h.g2.c346 (neg2 b43) b46
  have b8 : ¬ v 8 := u4x1 h.g0.c153 (neg2 b3) (neg2 b37) (neg2 b40)
  have b6 : ¬ v 6 := u4x1 h.g0.c152 (neg2 b3) (neg2 b37) (neg2 b39)
  have b45 : ¬ v 45 := u3x2 h.g2.c362 b8 b49
  have b48 : v 48 := u3x2 h.g2.c355 b6 (neg2 b43)
  have b2 : v 2 := u3x0 h.g1.c319 (neg2 b44) b45
  have b16 : v 16 := u3x0 h.g2.c389 b49 (neg2 b48)
  have b5 : ¬ v 5 := u4x1 h.g0.c81 (neg2 b2) (neg2 b38) (neg2 b39)
  have b13 : ¬ v 13 := u4x0 h.g0.c213 (neg2 b16) (neg2 b37) (neg2 b40)
  have b11 : v 11 := u3x2 h.g1.c330 b5 (neg2 b44)
  have b47 : ¬ v 47 := u3x1 h.g2.c373 b13 b46
  have b17 : v 17 := u3x1 h.g2.c377 b13 (neg2 b48)
  have b21 : v 21 := u3x0 h.g2.c416 b47 (neg2 b50)
  have b34 : ¬ v 34 := u4x2 h.g0.c208 (neg2 b16) (neg2 b17) (neg2 b35)
  have b36 : v 36 := u3x2 h.g3.c489 b34 b49
  have b27 : ¬ v 27 := u5x0 (d542 v h) (neg2 b21) b46 (neg2 b39) (neg2 b37)
  have b30 : v 30 := u3x2 h.g2.c444 b27 b47
  have b29 : ¬ v 29 := u4x0 h.g1.c285 (neg2 b30) (neg2 b35) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g0.c54 (neg2 b2) (neg2 b11) (neg2 b30)
  exact u3x3 h.g2.c439 b26 b29 b45

theorem d544 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 23 ∨ ¬ v 20 ∨ v 43 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : ¬ v 32 := u4x2 h.g1.c248 (neg2 b20) (neg2 b23) (neg2 b35)
  have b36 : v 36 := u3x2 h.g3.c471 b32 b43
  have b30 : ¬ v 30 := u4x1 h.g1.c285 (neg2 b29) (neg2 b35) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g1.c233 (neg2 b20) (neg2 b23) (neg2 b29)
  exact u3x3 h.g2.c435 b26 b43 b30

theorem d545 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 31 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x1 (d535 v h) (neg2 b50) (neg2 b38) (neg2 b37)
  have b44 : v 44 := u3x1 h.g2.c460 b31 b46
  have b35 : v 35 := u3x1 h.g3.c466 b31 b46
  have b43 : ¬ v 43 := u9x0 (d543 v h) (neg2 b35) (neg2 b44) b46 (neg2 b50) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b19 : ¬ v 19 := u4x0 h.g1.c256 (neg2 b20) (neg2 b37) (neg2 b38)
  have b21 : ¬ v 21 := u4x1 h.g1.c261 (neg2 b20) (neg2 b38) (neg2 b39)
  have b23 : v 23 := u3x1 h.g2.c403 b19 b46
  have b47 : v 47 := u3x1 h.g2.c416 b21 (neg2 b50)
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b16 : ¬ v 16 := u4x1 h.g0.c213 (neg2 b13) (neg2 b37) (neg2 b40)
  have b48 : ¬ v 48 := u3x2 h.g2.c389 b16 b49
  have b29 : ¬ v 29 := u5x0 (d544 v h) (neg2 b23) (neg2 b20) b43 (neg2 b35)
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  exact u4x4 h.g1.c287 (neg2 b25) (neg2 b27) (neg2 b37) (neg2 b39)

theorem d546 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 43 ∨ v 44 ∨ ¬ v 39 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c344 b44 (neg2 b45)
  exact u4x4 h.g0.c152 (neg2 b3) (neg2 b6) (neg2 b37) (neg2 b39)

theorem d547 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 48 ∨ v 45 ∨ ¬ v 36 ∨ v 44 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u4x0 h.g1.c287 (neg2 b27) (neg2 b37) (neg2 b39)
  have b26 : ¬ v 26 := u4x0 h.g1.c291 (neg2 b27) (neg2 b38) (neg2 b39)
  have b30 : v 30 := u3x2 h.g2.c426 b25 b44
  have b33 : ¬ v 33 := u4x2 h.g1.c282 (neg2 b27) (neg2 b30) (neg2 b36)
  have b29 : v 29 := u3x1 h.g2.c439 b26 b45
  have b35 : ¬ v 35 := u4x2 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b36)
  exact u3x3 h.g3.c484 b33 b35 b48

theorem d548 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x1 (d535 v h) (neg2 b50) (neg2 b38) (neg2 b37)
  have b46 : v 46 := u7x0 (d545 v h) b31 (neg2 b50) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b7 : v 7 := u3x0 h.g1.c335 b49 (neg2 b46)
  have b44 : ¬ v 44 := u5x1 (d539 v h) (neg2 b46) b49 (neg2 b40) (neg2 b38)
  have b2 : ¬ v 2 := u4x0 h.g0.c82 (neg2 b7) (neg2 b38) (neg2 b40)
  have b5 : ¬ v 5 := u4x0 h.g0.c85 (neg2 b7) (neg2 b39) (neg2 b40)
  have b36 : v 36 := u3x2 h.g2.c462 b31 b44
  have b9 : v 9 := u3x1 h.g1.c323 b2 (neg2 b46)
  have b43 : v 43 := u3x1 h.g1.c317 b2 (neg2 b46)
  have b47 : v 47 := u3x1 h.g1.c326 b5 (neg2 b46)
  have b45 : ¬ v 45 := u5x0 (d546 v h) (neg2 b43) b44 (neg2 b39) (neg2 b37)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b13 : ¬ v 13 := u4x0 h.g0.c211 (neg2 b14) (neg2 b37) (neg2 b38)
  have b48 : ¬ v 48 := u3x2 h.g2.c374 b13 (neg2 b47)
  have b18 : v 18 := u3x2 h.g2.c375 b13 (neg2 b47)
  have b27 : ¬ v 27 := u8x0 (d547 v h) b48 b45 (neg2 b36) b44 (neg2 b39) (neg2 b38) (neg2 b37)
  have b32 : ¬ v 32 := u4x2 h.g0.c204 (neg2 b14) (neg2 b18) (neg2 b36)
  have b29 : v 29 := u3x1 h.g2.c448 b27 b48
  have b35 : v 35 := u3x1 h.g3.c475 b32 b45
  have b28 : ¬ v 28 := u4x2 h.g0.c58 (neg2 b7) (neg2 b9) (neg2 b29)
  have b30 : ¬ v 30 := u4x1 h.g1.c285 (neg2 b29) (neg2 b35) (neg2 b36)
  exact u3x3 h.g2.c453 b28 b49 b30

theorem d549 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u6x0 (d548 v h) (neg2 b50) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b32 : ¬ v 32 := u4x1 h.g1.c301 (neg2 b31) (neg2 b37) (neg2 b38)
  have b49 : ¬ v 49 := u4x1 (d535 v h) (neg2 b50) (neg2 b38) (neg2 b37)
  have b7 : v 7 := u3x0 h.g1.c335 b49 (neg2 b46)
  have b44 : ¬ v 44 := u5x1 (d539 v h) (neg2 b46) b49 (neg2 b40) (neg2 b38)
  have b2 : ¬ v 2 := u4x0 h.g0.c82 (neg2 b7) (neg2 b38) (neg2 b40)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b43 : v 43 := u3x1 h.g1.c317 b2 (neg2 b46)
  have b20 : ¬ v 20 := u4x1 h.g1.c256 (neg2 b19) (neg2 b37) (neg2 b38)
  have b45 : ¬ v 45 := u5x0 (d546 v h) (neg2 b43) b44 (neg2 b39) (neg2 b37)
  have b23 : v 23 := u3x1 h.g2.c413 b20 (neg2 b50)
  have b35 : v 35 := u3x1 h.g3.c475 b32 b45
  exact u4x4 h.g1.c244 (neg2 b19) (neg2 b23) (neg2 b31) (neg2 b35)

theorem d550 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 31 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u4x1 h.g1.c303 (neg2 b31) (neg2 b37) (neg2 b40)
  have b36 : v 36 := u3x2 h.g3.c489 b34 b49
  have b8 : ¬ v 8 := u4x1 h.g0.c153 (neg2 b3) (neg2 b37) (neg2 b40)
  have b12 : ¬ v 12 := u4x1 h.g0.c140 (neg2 b3) (neg2 b31) (neg2 b36)
  exact u3x3 h.g2.c363 b8 b49 b12

theorem d551 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x1 (d535 v h) (neg2 b50) (neg2 b38) (neg2 b37)
  have b31 : v 31 := u6x0 (d548 v h) (neg2 b50) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b34 : ¬ v 34 := u4x1 h.g1.c303 (neg2 b31) (neg2 b37) (neg2 b40)
  have b36 : v 36 := u3x2 h.g3.c489 b34 b49
  have b46 : ¬ v 46 := u6x0 (d549 v h) (neg2 b50) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b3 : ¬ v 3 := u5x0 (d550 v h) (neg2 b31) b49 (neg2 b40) (neg2 b37)
  have b43 : ¬ v 43 := u3x1 h.g2.c346 b3 b46
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b21 : ¬ v 21 := u4x1 h.g1.c261 (neg2 b20) (neg2 b38) (neg2 b39)
  have b47 : v 47 := u3x1 h.g2.c416 b21 (neg2 b50)
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b16 : ¬ v 16 := u4x1 h.g0.c213 (neg2 b13) (neg2 b37) (neg2 b40)
  have b18 : ¬ v 18 := u4x1 h.g0.c200 (neg2 b13) (neg2 b31) (neg2 b36)
  exact u3x3 h.g2.c390 b16 b49 b18

theorem d552 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 46 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u5x0 (d551 v h) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b8 : v 8 := u3x0 h.g2.c361 b49 b50
  have b16 : v 16 := u3x0 h.g2.c388 b49 b50
  have b28 : v 28 := u3x0 h.g2.c451 b49 b50
  have b3 : ¬ v 3 := u4x0 h.g0.c153 (neg2 b8) (neg2 b37) (neg2 b40)
  have b13 : ¬ v 13 := u4x0 h.g0.c213 (neg2 b16) (neg2 b37) (neg2 b40)
  have b14 : ¬ v 14 := u4x0 h.g0.c217 (neg2 b16) (neg2 b38) (neg2 b40)
  have b27 : ¬ v 27 := u4x0 h.g1.c295 (neg2 b28) (neg2 b39) (neg2 b40)
  have b43 : ¬ v 43 := u3x1 h.g2.c346 b3 b46
  have b47 : ¬ v 47 := u3x1 h.g2.c373 b13 b46
  have b48 : ¬ v 48 := u3x2 h.g2.c380 b14 b43
  exact u3x3 h.g2.c442 b27 b47 b48

theorem d553 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 17 ∨ ¬ v 14 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : ¬ v 36 := u4x3 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35)
  have b32 : ¬ v 32 := u4x2 h.g0.c203 (neg2 b14) (neg2 b17) (neg2 b35)
  exact u3x3 h.g3.c471 b32 b43 b36

theorem d554 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 46 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  exact u4x4 h.g1.c303 (neg2 b31) (neg2 b34) (neg2 b37) (neg2 b40)

theorem d555 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 14 ∨ v 43 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u4x2 h.g0.c188 (neg2 b14) (neg2 b17) (neg2 b29)
  have b30 : ¬ v 30 := u6x2 (d553 v h) (neg2 b35) (neg2 b29) (neg2 b17) (neg2 b14) b43
  exact u3x3 h.g2.c435 b26 b43 b30

theorem d556 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 46 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  exact u4x4 h.g1.c288 (neg2 b25) (neg2 b28) (neg2 b37) (neg2 b40)

theorem d557 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 48 ∨ v 46 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b13 : ¬ v 13 := u4x0 h.g0.c211 (neg2 b14) (neg2 b37) (neg2 b38)
  have b17 : ¬ v 17 := u5x1 (d555 v h) (neg2 b29) (neg2 b14) b43 (neg2 b35)
  exact u3x3 h.g2.c376 b13 b17 b46

theorem d558 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u5x0 (d551 v h) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b49 : v 49 := u6x0 (d552 v h) b46 (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b19 : v 19 := u3x0 h.g2.c400 (neg2 b49) b46
  have b21 : ¬ v 21 := u4x1 h.g1.c257 (neg2 b19) (neg2 b37) (neg2 b39)
  have b48 : v 48 := u3x2 h.g2.c418 b21 (neg2 b49)
  have b35 : v 35 := u5x0 (d554 v h) b46 b50 (neg2 b40) (neg2 b37)
  have b29 : v 29 := u5x0 (d556 v h) b46 b50 (neg2 b40) (neg2 b37)
  have b43 : v 43 := u7x0 (d557 v h) (neg2 b29) (neg2 b35) (neg2 b48) b46 (neg2 b38) (neg2 b37)
  have b3 : v 3 := u3x0 h.g2.c346 (neg2 b43) b46
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  exact u4x4 h.g0.c153 (neg2 b3) (neg2 b8) (neg2 b37) (neg2 b40)

theorem d559 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 17 ∨ ¬ v 13 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b31 : ¬ v 31 := u4x2 h.g0.c199 (neg2 b13) (neg2 b17) (neg2 b35)
  have b36 : v 36 := u3x2 h.g2.c462 b31 b44
  have b25 : ¬ v 25 := u4x2 h.g0.c184 (neg2 b13) (neg2 b17) (neg2 b29)
  have b30 : ¬ v 30 := u4x1 h.g1.c285 (neg2 b29) (neg2 b35) (neg2 b36)
  exact u3x3 h.g2.c426 b25 b44 b30

theorem d560 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 45 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  exact u4x4 h.g1.c292 (neg2 b26) (neg2 b28) (neg2 b38) (neg2 b40)

theorem d561 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 40 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u5x0 (d551 v h) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b46 : v 46 := u5x0 (d558 v h) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b44 : ¬ v 44 := u5x0 (d537 v h) (neg2 b46) b50 (neg2 b40) (neg2 b38)
  have b45 : ¬ v 45 := u5x0 (d546 v h) (neg2 b43) b44 (neg2 b39) (neg2 b37)
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b6 : ¬ v 6 := u4x0 h.g0.c160 (neg2 b8) (neg2 b39) (neg2 b40)
  have b48 : v 48 := u3x2 h.g2.c355 b6 (neg2 b43)
  have b13 : v 13 := u3x0 h.g2.c371 b44 (neg2 b48)
  have b16 : ¬ v 16 := u4x1 h.g0.c213 (neg2 b13) (neg2 b37) (neg2 b40)
  have b17 : v 17 := u3x1 h.g2.c394 b16 b50
  have b29 : v 29 := u5x0 (d560 v h) b45 b50 (neg2 b40) (neg2 b38)
  have b35 : ¬ v 35 := u5x1 (d559 v h) (neg2 b29) (neg2 b17) (neg2 b13) b44
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  exact u4x4 h.g1.c307 (neg2 b32) (neg2 b34) (neg2 b38) (neg2 b40)

theorem d562 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 48 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  exact u4x4 h.g1.c310 (neg2 b33) (neg2 b34) (neg2 b39) (neg2 b40)

theorem d563 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 9 ∨ ¬ v 2 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b32 : ¬ v 32 := u4x2 h.g0.c68 (neg2 b2) (neg2 b9) (neg2 b35)
  have b36 : v 36 := u3x2 h.g3.c471 b32 b43
  have b26 : ¬ v 26 := u4x2 h.g0.c53 (neg2 b2) (neg2 b9) (neg2 b29)
  have b30 : ¬ v 30 := u4x1 h.g1.c285 (neg2 b29) (neg2 b35) (neg2 b36)
  exact u3x3 h.g2.c435 b26 b43 b30

theorem d564 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : ¬ v 50 := u5x0 (d551 v h) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b46 : v 46 := u5x0 (d558 v h) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b43 : ¬ v 43 := u5x0 (d561 v h) (neg2 b40) (neg2 b39) (neg2 b38) (neg2 b37)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b5 : ¬ v 5 := u4x1 h.g0.c81 (neg2 b2) (neg2 b38) (neg2 b39)
  have b9 : v 9 := u3x1 h.g1.c332 b5 (neg2 b46)
  have b47 : v 47 := u3x1 h.g1.c326 b5 (neg2 b46)
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b13 : ¬ v 13 := u4x0 h.g0.c213 (neg2 b16) (neg2 b37) (neg2 b40)
  have b48 : ¬ v 48 := u3x2 h.g2.c374 b13 (neg2 b47)
  have b35 : v 35 := u5x0 (d562 v h) b48 b50 (neg2 b40) (neg2 b39)
  have b29 : ¬ v 29 := u5x0 (d563 v h) (neg2 b35) (neg2 b9) (neg2 b2) b43
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  exact u4x4 h.g1.c295 (neg2 b27) (neg2 b28) (neg2 b39) (neg2 b40)

theorem d567 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 38 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 h.g1.c335 b49 (neg2 b46)
  have b2 : ¬ v 2 := u4x0 h.g0.c82 (neg2 b7) (neg2 b38) (neg2 b40)
  have b9 : ¬ v 9 := u4x1 h.g0.c88 (neg2 b7) (neg2 b40) (neg2 b41)
  exact u3x3 h.g1.c323 b2 b9 (neg2 b46)

theorem d570 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 48 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  exact u4x4 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d571 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 29 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : ¬ v 28 := u4x0 h.g1.c298 (neg2 b29) (neg2 b40) (neg2 b41)
  have b30 : v 30 := u3x2 h.g2.c453 b28 b49
  have b34 : ¬ v 34 := u4x0 h.g1.c313 (neg2 b35) (neg2 b40) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35)
  exact u3x3 h.g3.c489 b34 b49 b36

theorem d572 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 49 ∨ ¬ v 13 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u3x0 h.g2.c362 b49 (neg2 b45)
  have b10 : ¬ v 10 := u4x1 h.g0.c163 (neg2 b8) (neg2 b40) (neg2 b41)
  have b3 : v 3 := u3x0 h.g2.c349 b10 b46
  have b6 : v 6 := u3x0 h.g2.c359 b10 (neg2 b45)
  have b16 : ¬ v 16 := u4x3 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13)
  have b48 : ¬ v 48 := u3x2 h.g2.c389 b16 b49
  have b29 : v 29 := u5x0 (d570 v h) b48 (neg2 b6) (neg2 b3) b46
  have b35 : ¬ v 35 := u5x0 (d571 v h) (neg2 b29) b49 (neg2 b41) (neg2 b40)
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  exact u4x4 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b31) (neg2 b33)

theorem d574 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 48 ∨ ¬ v 21 ∨ ¬ v 19 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  exact u4x4 h.g1.c242 (neg2 b19) (neg2 b21) (neg2 b31) (neg2 b33)

theorem d575 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 43 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : ¬ v 32 := u4x0 h.g1.c308 (neg2 b35) (neg2 b38) (neg2 b41)
  have b36 : v 36 := u3x2 h.g3.c471 b32 b43
  have b26 : ¬ v 26 := u4x0 h.g1.c293 (neg2 b29) (neg2 b38) (neg2 b41)
  have b30 : ¬ v 30 := u4x1 h.g1.c285 (neg2 b29) (neg2 b35) (neg2 b36)
  exact u3x3 h.g2.c435 b26 b43 b30

theorem d576 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 48 ∨ ¬ v 21 ∨ ¬ v 19 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  exact u4x4 h.g0.c227 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d583 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 45 ∨ v 46 ∨ ¬ v 20 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  exact u4x4 h.g1.c241 (neg2 b19) (neg2 b20) (neg2 b31) (neg2 b32)

theorem d584 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 39 ∨ v 47 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x0 h.g1.c311 (neg2 b35) (neg2 b39) (neg2 b41)
  have b36 : v 36 := u3x2 h.g3.c480 b33 b47
  have b27 : ¬ v 27 := u4x0 h.g1.c296 (neg2 b29) (neg2 b39) (neg2 b41)
  have b30 : ¬ v 30 := u4x1 h.g1.c285 (neg2 b29) (neg2 b35) (neg2 b36)
  exact u3x3 h.g2.c444 b27 b47 b30

theorem d585 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 50 ∨ ¬ v 39 ∨ v 47 ∨ ¬ v 41 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : v 21 := u3x0 h.g2.c416 b47 (neg2 b50)
  have b23 : ¬ v 23 := u4x1 h.g1.c266 (neg2 b21) (neg2 b39) (neg2 b41)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b19 : v 19 := u3x0 h.g2.c404 b23 (neg2 b50)
  have b3 : v 3 := u3x0 h.g2.c346 (neg2 b43) b46
  have b6 : ¬ v 6 := u4x1 h.g0.c107 (neg2 b3) (neg2 b19) (neg2 b21)
  have b45 : ¬ v 45 := u3x2 h.g2.c356 b6 (neg2 b43)
  have b35 : v 35 := u5x0 (d583 v h) b45 b46 (neg2 b20) (neg2 b19)
  have b29 : ¬ v 29 := u5x0 (d584 v h) (neg2 b35) (neg2 b39) b47 (neg2 b41)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  exact u4x4 h.g0.c226 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d589 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 46 ∨ ¬ v 47 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 h.g2.c346 (neg2 b43) b46
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  exact u4x4 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13) (neg2 b16)

theorem d593 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 14 ∨ v 45 ∨ ¬ v 13 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  exact u4x4 h.g0.c196 (neg2 b13) (neg2 b14) (neg2 b31) (neg2 b32)

theorem d595 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ ¬ v 50 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u3x0 h.g2.c401 (neg2 b49) (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c410 (neg2 b49) (neg2 b50)
  exact u4x4 h.g0.c166 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d600 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 47 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  exact u4x4 h.g0.c104 (neg2 b8) (neg2 b12) (neg2 b16) (neg2 b18)

theorem d602 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 37 ∨ v 44 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u4x0 h.g1.c289 (neg2 b29) (neg2 b37) (neg2 b41)
  have b30 : v 30 := u3x2 h.g2.c426 b25 b44
  have b31 : ¬ v 31 := u4x0 h.g1.c304 (neg2 b35) (neg2 b37) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35)
  exact u3x3 h.g2.c462 b31 b44 b36

theorem d606 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 49 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b20 : v 20 := u3x0 h.g2.c409 (neg2 b49) b45
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b48 : ¬ v 48 := u3x2 h.g2.c392 b16 (neg2 b47)
  exact u3x3 h.g2.c418 b21 (neg2 b49) b48

theorem d607 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  have b5 : v 5 := u3x0 h.g1.c329 (neg2 b44) (neg2 b46)
  have b7 : v 7 := u3x0 h.g1.c338 (neg2 b44) (neg2 b46)
  have b45 : v 45 := u6x0 (d606 v h) (neg2 b7) (neg2 b5) (neg2 b2) (neg2 b49) (neg2 b47)
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b8 : v 8 := u3x0 h.g2.c365 (neg2 b43) (neg2 b45)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d608 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b46 : ¬ v 46 := u5x0 (d607 v h) (neg2 b44) (neg2 b49) (neg2 b47) (neg2 b43)
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b3 : v 3 := u3x0 h.g2.c346 (neg2 b43) b46
  have b50 : v 50 := u4x0 (d589 v h) b46 (neg2 b47) (neg2 b43)
  have b19 : v 19 := u3x0 h.g2.c400 (neg2 b49) b46
  have b21 : v 21 := u3x0 h.g2.c419 (neg2 b49) (neg2 b50)
  have b14 : ¬ v 14 := u4x1 (d595 v h) (neg2 b49) (neg2 b50) (neg2 b13)
  have b6 : ¬ v 6 := u4x1 h.g0.c107 (neg2 b3) (neg2 b19) (neg2 b21)
  have b48 : ¬ v 48 := u3x2 h.g2.c383 b14 (neg2 b47)
  exact u3x3 h.g2.c355 b6 (neg2 b43) b48

theorem d610 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 49 ∨ ¬ v 47 ∨ ¬ v 41 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b45 : ¬ v 45 := u6x0 (d572 v h) b49 (neg2 b13) b46 (neg2 b41) (neg2 b40)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b35 : v 35 := u5x0 (d593 v h) (neg2 b14) b45 (neg2 b13) b46
  have b29 : ¬ v 29 := u5x1 (d571 v h) (neg2 b35) b49 (neg2 b41) (neg2 b40)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  exact u4x4 h.g0.c181 (neg2 b13) (neg2 b14) (neg2 b25) (neg2 b26)

theorem d611 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 45 ∨ v 48 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  exact u4x4 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d612 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u3x0 h.g2.c355 (neg2 b43) b48
  have b8 : ¬ v 8 := u4x3 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6)
  have b45 : ¬ v 45 := u3x2 h.g2.c365 b8 (neg2 b43)
  have b29 : v 29 := u5x0 (d611 v h) b45 b48 (neg2 b5) (neg2 b2)
  have b35 : ¬ v 35 := u5x0 (d571 v h) (neg2 b29) b49 (neg2 b41) (neg2 b40)
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32) (neg2 b33)

theorem d613 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 49 ∨ ¬ v 47 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : v 46 := u5x0 (d610 v h) b49 (neg2 b47) (neg2 b41) (neg2 b40)
  have b7 : v 7 := u3x0 h.g1.c335 b49 (neg2 b46)
  have b2 : v 2 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  have b5 : v 5 := u3x0 h.g1.c329 (neg2 b44) (neg2 b46)
  have b48 : v 48 := u8x0 (d612 v h) (neg2 b5) (neg2 b2) (neg2 b7) b49 (neg2 b41) (neg2 b43) (neg2 b40)
  have b14 : v 14 := u3x0 h.g2.c383 (neg2 b47) (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c392 (neg2 b47) (neg2 b48)
  exact u4x4 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14) (neg2 b16)

theorem d616 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 45 ∨ v 50 ∨ ¬ v 7 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b32) (neg2 b34)

theorem d618 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 45 ∨ v 50 ∨ ¬ v 14 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  exact u4x4 h.g0.c187 (neg2 b14) (neg2 b16) (neg2 b26) (neg2 b28)

theorem d624 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 29 ∨ ¬ v 44 ∨ v 48 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b6 : v 6 := u3x0 h.g2.c355 (neg2 b43) b48
  have b2 : v 2 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  have b7 : v 7 := u3x0 h.g1.c338 (neg2 b44) (neg2 b46)
  have b45 : v 45 := u5x1 (d611 v h) b29 b48 (neg2 b5) (neg2 b2)
  have b8 : ¬ v 8 := u4x3 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6)
  exact u3x3 h.g2.c365 b8 (neg2 b43) (neg2 b45)

theorem d626 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 50 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  exact u4x4 h.g0.c130 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d628 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 8 ∨ v 50 ∨ ¬ v 3 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  exact u4x4 h.g0.c138 (neg2 b3) (neg2 b8) (neg2 b31) (neg2 b34)

theorem d630 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 46 ∨ v 50 ∨ ¬ v 16 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  exact u4x4 h.g0.c183 (neg2 b13) (neg2 b16) (neg2 b25) (neg2 b28)

theorem d637 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 41 ∨ v 43 ∨ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u5x3 (d576 v h) b29 b48 (neg2 b21) b46
  have b49 : ¬ v 49 := u3x1 h.g2.c400 b19 b46
  have b23 : v 23 := u3x1 h.g2.c403 b19 b46
  have b20 : ¬ v 20 := u4x0 h.g1.c263 (neg2 b23) (neg2 b38) (neg2 b41)
  have b39 : ¬ v 39 := u4x2 h.g1.c266 (neg2 b21) (neg2 b23) (neg2 b41)
  have b50 : ¬ v 50 := u3x2 h.g2.c407 b20 b43
  have b45 : v 45 := u3x2 h.g2.c406 b20 b43
  have b47 : v 47 := u3x1 h.g3.c514 b39 b48
  have b40 : v 40 := u3x0 h.g3.c523 b49 b50
  have b13 : ¬ v 13 := u6x2 (d572 v h) (neg2 b45) b49 b46 (neg2 b41) (neg2 b40)
  exact u3x3 h.g2.c373 b13 (neg2 b47) b46

theorem d638 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 38 ∨ ¬ v 41 ∨ v 43 ∨ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b17 : ¬ v 17 := u4x1 h.g0.c218 (neg2 b14) (neg2 b38) (neg2 b41)
  have b13 : v 13 := u3x0 h.g2.c377 b17 (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c395 b17 (neg2 b48)
  have b50 : v 50 := u5x2 (d630 v h) b29 b46 (neg2 b16) (neg2 b13)
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b23 : ¬ v 23 := u4x1 h.g1.c263 (neg2 b20) (neg2 b38) (neg2 b41)
  have b19 : ¬ v 19 := u4x2 h.g0.c166 (neg2 b13) (neg2 b14) (neg2 b20)
  exact u3x3 h.g2.c403 b19 b23 b46

theorem d639 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 38 ∨ v 29 ∨ ¬ v 41 ∨ v 43 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b21 : ¬ v 21 := u7x1 (d637 v h) b48 (neg2 b38) (neg2 b41) b43 b46 b29
  have b49 : ¬ v 49 := u3x1 h.g2.c418 b21 b48
  have b23 : v 23 := u3x1 h.g2.c421 b21 b48
  have b47 : v 47 := u3x1 h.g2.c415 b21 b48
  have b20 : ¬ v 20 := u4x0 h.g1.c263 (neg2 b23) (neg2 b38) (neg2 b41)
  have b40 : ¬ v 40 := u5x4 (d610 v h) b46 b49 (neg2 b47) (neg2 b41)
  have b50 : ¬ v 50 := u3x2 h.g2.c407 b20 b43
  exact u3x3 h.g3.c523 b40 b49 b50

theorem d640 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ v 29 ∨ v 43 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u6x0 (d638 v h) (neg2 b38) (neg2 b41) b43 b46 b29
  exact u6x6 (d639 v h) b48 (neg2 b38) b29 (neg2 b41) b43 b46

theorem d642 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 23 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b24 : ¬ v 24 := u4x1 h.g1.c270 (neg2 b23) (neg2 b41) (neg2 b42)
  have b20 : v 20 := u3x0 h.g2.c408 b43 b24
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b32 : ¬ v 32 := u4x2 h.g1.c248 (neg2 b20) (neg2 b23) (neg2 b35)
  exact u3x3 h.g3.c471 b32 b43 b36

theorem d643 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 27 ∨ v 48 ∨ ¬ v 25 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  exact u4x4 h.g1.c272 (neg2 b25) (neg2 b27) (neg2 b31) (neg2 b33)

theorem d644 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 41 ∨ v 43 ∨ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b38 : ¬ v 38 := u5x0 (d640 v h) (neg2 b41) b29 b43 b46
  have b42 : v 42 := u3x2 h.g3.c507 b38 b43
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b35 : v 35 := u5x0 (d643 v h) (neg2 b27) b48 (neg2 b25) b46
  have b23 : ¬ v 23 := u5x1 (d642 v h) (neg2 b35) (neg2 b42) (neg2 b41) b43
  have b21 : v 21 := u3x0 h.g2.c421 b23 b48
  have b19 : v 19 := u3x0 h.g2.c403 b23 b46
  exact u5x5 (d576 v h) b29 b48 (neg2 b21) (neg2 b19) b46

theorem d645 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 19 ∨ ¬ v 48 ∨ v 43 ∨ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b13 : v 13 := u3x0 h.g2.c377 b17 (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c395 b17 (neg2 b48)
  have b20 : ¬ v 20 := u4x3 h.g0.c166 (neg2 b13) (neg2 b14) (neg2 b19)
  have b50 : v 50 := u5x2 (d630 v h) b29 b46 (neg2 b16) (neg2 b13)
  exact u3x3 h.g2.c407 b20 b43 (neg2 b50)

theorem d646 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 17 ∨ ¬ v 14 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b32 : ¬ v 32 := u4x2 h.g0.c203 (neg2 b14) (neg2 b17) (neg2 b35)
  exact u3x3 h.g3.c471 b32 b43 b36

theorem d647 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 31 ∨ ¬ v 19 ∨ v 23 ∨ v 43 ∨ ¬ v 25 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b30 : ¬ v 30 := u4x1 h.g1.c275 (neg2 b25) (neg2 b31) (neg2 b36)
  have b24 : ¬ v 24 := u4x1 h.g1.c245 (neg2 b19) (neg2 b31) (neg2 b36)
  have b26 : v 26 := u3x0 h.g2.c441 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b20 : v 20 := u3x0 h.g2.c408 b43 b24
  have b21 : v 21 := u3x0 h.g2.c423 b23 b24
  exact u4x4 h.g0.c231 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d648 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 41 ∨ v 43 ∨ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u5x0 (d644 v h) (neg2 b41) b43 b46 b29
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b38 : ¬ v 38 := u5x0 (d640 v h) (neg2 b41) b29 b43 b46
  have b42 : v 42 := u3x2 h.g3.c507 b38 b43
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b19 : v 19 := u3x0 h.g2.c403 b23 b46
  have b17 : v 17 := u6x0 (d645 v h) (neg2 b19) (neg2 b48) b43 b46 b29
  have b35 : ¬ v 35 := u6x0 (d646 v h) (neg2 b17) (neg2 b14) (neg2 b42) (neg2 b41) b43
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b36 : ¬ v 36 := u7x0 (d647 v h) (neg2 b31) (neg2 b19) b23 b43 (neg2 b25) b29
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b34 : v 34 := u3x0 h.g3.c495 b35 b36
  have b20 : ¬ v 20 := u4x1 h.g1.c241 (neg2 b19) (neg2 b31) (neg2 b32)
  have b28 : ¬ v 28 := u4x1 h.g1.c273 (neg2 b25) (neg2 b31) (neg2 b34)
  have b50 : ¬ v 50 := u3x2 h.g2.c407 b20 b43
  exact u3x3 h.g2.c457 b28 b29 b50

theorem d649 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 43 ∨ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b38 : ¬ v 38 := u5x0 (d640 v h) (neg2 b41) b29 b43 b46
  have b42 : v 42 := u3x2 h.g3.c507 b38 b43
  have b48 : v 48 := u5x0 (d644 v h) (neg2 b41) b43 b46 b29
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b23 : v 23 := u5x0 (d648 v h) (neg2 b41) b43 b46 b29
  have b24 : ¬ v 24 := u4x1 h.g1.c270 (neg2 b23) (neg2 b41) (neg2 b42)
  have b35 : ¬ v 35 := u5x0 (d642 v h) (neg2 b23) (neg2 b42) (neg2 b41) b43
  have b20 : v 20 := u3x0 h.g2.c408 b43 b24
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b17 : ¬ v 17 := u4x1 h.g0.c173 (neg2 b14) (neg2 b20) (neg2 b23)
  have b13 : v 13 := u3x0 h.g2.c377 b17 (neg2 b48)
  have b26 : ¬ v 26 := u4x3 h.g0.c181 (neg2 b13) (neg2 b14) (neg2 b25)
  have b32 : ¬ v 32 := u4x3 h.g0.c196 (neg2 b13) (neg2 b14) (neg2 b31)
  have b30 : v 30 := u3x2 h.g2.c435 b26 b43
  have b36 : v 36 := u3x2 h.g3.c477 b32 b35
  exact u4x4 h.g1.c275 (neg2 b25) (neg2 b30) (neg2 b31) (neg2 b36)

theorem d650 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 31 ∨ ¬ v 25 ∨ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : ¬ v 30 := u4x1 h.g1.c275 (neg2 b25) (neg2 b31) (neg2 b36)
  have b42 : ¬ v 42 := u4x3 h.g1.c305 (neg2 b31) (neg2 b36) (neg2 b37)
  have b26 : v 26 := u3x0 h.g2.c441 b29 b30
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  exact u4x4 h.g1.c286 (neg2 b25) (neg2 b26) (neg2 b37) (neg2 b38)

theorem d651 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 31 ∨ v 43 ∨ ¬ v 25 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : ¬ v 36 := u6x0 (d650 v h) (neg2 b37) (neg2 b31) (neg2 b25) b29 b43
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b38 : ¬ v 38 := u4x3 h.g1.c301 (neg2 b31) (neg2 b32) (neg2 b37)
  have b26 : ¬ v 26 := u4x1 h.g1.c271 (neg2 b25) (neg2 b31) (neg2 b32)
  have b42 : v 42 := u3x2 h.g3.c507 b38 b43
  have b30 : v 30 := u3x2 h.g2.c435 b26 b43
  exact u4x4 h.g1.c290 (neg2 b25) (neg2 b30) (neg2 b37) (neg2 b42)

theorem d652 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b41 : ¬ v 41 := u4x0 (d649 v h) b43 b46 b29
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  exact u5x5 (d651 v h) (neg2 b37) (neg2 b31) b43 (neg2 b25) b29

theorem d653 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 25 ∨ v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b46 : v 46 := u4x0 (d652 v h) b29 b35 b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b26 : ¬ v 26 := u4x1 h.g1.c271 (neg2 b25) (neg2 b31) (neg2 b32)
  have b30 : v 30 := u3x2 h.g2.c435 b26 b43
  have b36 : ¬ v 36 := u4x3 h.g1.c275 (neg2 b25) (neg2 b30) (neg2 b31)
  have b33 : v 33 := u3x0 h.g3.c486 b35 b36
  have b34 : v 34 := u3x0 h.g3.c495 b35 b36
  have b27 : ¬ v 27 := u4x1 h.g1.c272 (neg2 b25) (neg2 b31) (neg2 b33)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b28 : ¬ v 28 := u4x1 h.g1.c273 (neg2 b25) (neg2 b31) (neg2 b34)
  have b7 : ¬ v 7 := u4x1 h.g0.c67 (neg2 b2) (neg2 b32) (neg2 b34)
  have b48 : v 48 := u3x2 h.g2.c448 b27 b29
  have b47 : v 47 := u3x1 h.g1.c326 b5 (neg2 b46)
  have b50 : v 50 := u3x2 h.g2.c457 b28 b29
  have b49 : v 49 := u3x1 h.g1.c335 b7 (neg2 b46)
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b13 : v 13 := u3x0 h.g2.c374 (neg2 b47) (neg2 b48)
  exact u4x4 (d595 v h) (neg2 b49) (neg2 b14) (neg2 b50) (neg2 b13)

theorem d654 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 25 ∨ v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b46 : v 46 := u4x0 (d652 v h) b29 b35 b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b32 : ¬ v 32 := u6x0 (d653 v h) (neg2 b31) (neg2 b25) b29 b35 b43
  have b36 : v 36 := u3x2 h.g3.c477 b32 b35
  have b30 : ¬ v 30 := u4x1 h.g1.c275 (neg2 b25) (neg2 b31) (neg2 b36)
  have b26 : v 26 := u3x0 h.g2.c441 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b28 : v 28 := u3x0 h.g2.c459 b29 b30
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c52 (neg2 b2) (neg2 b26) (neg2 b28)
  have b33 : ¬ v 33 := u4x3 h.g1.c272 (neg2 b25) (neg2 b27) (neg2 b31)
  have b34 : ¬ v 34 := u4x3 h.g1.c273 (neg2 b25) (neg2 b28) (neg2 b31)
  have b47 : v 47 := u3x1 h.g1.c326 b5 (neg2 b46)
  have b49 : v 49 := u3x1 h.g1.c335 b7 (neg2 b46)
  have b48 : v 48 := u3x2 h.g3.c484 b33 b35
  have b50 : v 50 := u3x2 h.g3.c493 b34 b35
  have b14 : v 14 := u3x0 h.g2.c383 (neg2 b47) (neg2 b48)
  have b13 : v 13 := u3x0 h.g2.c374 (neg2 b47) (neg2 b48)
  exact u4x4 (d595 v h) (neg2 b49) (neg2 b14) (neg2 b50) (neg2 b13)

theorem d655 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 47 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b13 : v 13 := u3x0 h.g2.c374 (neg2 b47) (neg2 b48)
  exact u4x4 h.g0.c181 (neg2 b13) (neg2 b14) (neg2 b25) (neg2 b26)

theorem d656 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 25 ∨ v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b31 : ¬ v 31 := u5x0 (d654 v h) (neg2 b25) b29 b35 b43
  have b36 : v 36 := u3x2 h.g3.c468 b31 b35
  have b46 : v 46 := u4x0 (d652 v h) b29 b35 b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b26 : v 26 := u3x0 h.g2.c441 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b28 : v 28 := u3x0 h.g2.c459 b29 b30
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  have b7 : ¬ v 7 := u4x1 h.g0.c52 (neg2 b2) (neg2 b26) (neg2 b28)
  have b47 : v 47 := u3x1 h.g1.c326 b5 (neg2 b46)
  have b49 : v 49 := u3x1 h.g1.c335 b7 (neg2 b46)
  have b48 : ¬ v 48 := u5x0 (d655 v h) (neg2 b47) (neg2 b26) (neg2 b25) b43
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b24 : ¬ v 24 := u4x1 h.g1.c252 (neg2 b21) (neg2 b33) (neg2 b36)
  have b20 : ¬ v 20 := u4x0 h.g0.c231 (neg2 b21) (neg2 b26) (neg2 b27)
  exact u3x3 h.g2.c408 b20 b43 b24

theorem d657 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 30 ∨ ¬ v 36 ∨ v 29 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  exact u4x4 h.g1.c282 (neg2 b27) (neg2 b30) (neg2 b33) (neg2 b36)

theorem d658 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 48 ∨ ¬ v 25 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b47 : ¬ v 47 := u5x1 (d655 v h) (neg2 b48) (neg2 b26) (neg2 b25) b43
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  exact u3x3 h.g1.c326 b5 b47 (neg2 b46)

theorem d659 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 45 ∨ ¬ v 27 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 25 ∨ ¬ v 2 ∨ ¬ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b6 : v 6 := u3x0 h.g2.c353 b47 (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g0.c122 (neg2 b6) (neg2 b25) (neg2 b27)
  have b44 : v 44 := u3x1 h.g2.c344 b3 (neg2 b45)
  have b7 : v 7 := u3x0 h.g1.c338 (neg2 b44) (neg2 b46)
  have b28 : ¬ v 28 := u4x3 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b50 : v 50 := u3x2 h.g2.c457 b28 b29
  have b49 : v 49 := u3x1 h.g2.c389 b16 (neg2 b48)
  have b21 : v 21 := u3x0 h.g2.c419 (neg2 b49) (neg2 b50)
  have b19 : v 19 := u3x0 h.g2.c401 (neg2 b49) (neg2 b50)
  exact u4x4 h.g0.c227 (neg2 b19) (neg2 b21) (neg2 b25) (neg2 b27)

theorem d660 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 25 ∨ ¬ v 2 ∨ ¬ v 46 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : v 13 := u3x0 h.g2.c374 (neg2 b47) (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c392 (neg2 b47) (neg2 b48)
  have b28 : ¬ v 28 := u4x3 h.g0.c183 (neg2 b13) (neg2 b16) (neg2 b25)
  have b7 : ¬ v 7 := u4x1 h.g0.c22 (neg2 b2) (neg2 b14) (neg2 b16)
  have b50 : v 50 := u3x2 h.g2.c457 b28 b29
  have b49 : v 49 := u3x1 h.g1.c335 b7 (neg2 b46)
  exact u4x4 (d595 v h) (neg2 b49) (neg2 b14) (neg2 b50) (neg2 b13)

theorem d661 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 48 ∨ ¬ v 25 ∨ ¬ v 46 ∨ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b47 : ¬ v 47 := u7x0 (d660 v h) (neg2 b14) (neg2 b48) (neg2 b25) (neg2 b2) (neg2 b46) b29
  have b26 : ¬ v 26 := u6x0 (d658 v h) (neg2 b27) (neg2 b48) (neg2 b25) (neg2 b46) b43
  have b45 : ¬ v 45 := u9x1 (d659 v h) b47 (neg2 b27) (neg2 b14) (neg2 b48) (neg2 b25) (neg2 b2) (neg2 b46) b29
  exact u3x3 h.g2.c433 b26 b43 b45

theorem d662 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 30 ∨ ¬ v 36 ∨ v 29 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  exact u4x4 h.g1.c279 (neg2 b26) (neg2 b30) (neg2 b32) (neg2 b36)

theorem d664 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 5 ∨ v 47 ∨ ¬ v 2 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b21 : v 21 := u3x0 h.g2.c416 b47 (neg2 b50)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20) (neg2 b21)

theorem d665 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b46 : v 46 := u4x0 (d652 v h) b29 b35 b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b31 : ¬ v 31 := u5x0 (d654 v h) (neg2 b25) b29 b35 b43
  have b36 : v 36 := u3x2 h.g3.c468 b31 b35
  have b30 : v 30 := u5x0 (d656 v h) (neg2 b25) b29 b35 b43
  have b48 : v 48 := u5x0 (d657 v h) (neg2 b30) (neg2 b36) b29 b35
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b47 : ¬ v 47 := u7x0 (d660 v h) (neg2 b14) (neg2 b48) (neg2 b25) (neg2 b2) (neg2 b46) b29
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b50 : ¬ v 50 := u5x0 (d664 v h) (neg2 b5) b47 (neg2 b2) b43
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  exact u4x4 h.g1.c284 (neg2 b28) (neg2 b30) (neg2 b34) (neg2 b36)

theorem d666 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 28 ∨ ¬ v 48 ∨ v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b25 : ¬ v 25 := u4x0 (d665 v h) b29 b35 b43
  have b30 : v 30 := u3x2 h.g2.c432 b25 b29
  have b46 : v 46 := u4x0 (d652 v h) b29 b35 b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b36 : ¬ v 36 := u4x3 h.g1.c284 (neg2 b28) (neg2 b30) (neg2 b34)
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b31 : v 31 := u3x0 h.g3.c468 b35 b36
  have b13 : ¬ v 13 := u4x0 h.g0.c196 (neg2 b14) (neg2 b31) (neg2 b32)
  have b7 : ¬ v 7 := u4x1 h.g0.c67 (neg2 b2) (neg2 b32) (neg2 b34)
  have b44 : v 44 := u3x1 h.g2.c371 b13 (neg2 b48)
  exact u3x3 h.g1.c338 b7 (neg2 b44) (neg2 b46)

theorem d667 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 50 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b44 : ¬ v 44 := u3x1 h.g1.c338 b7 (neg2 b46)
  have b49 : v 49 := u3x1 h.g1.c335 b7 (neg2 b46)
  have b13 : v 13 := u3x0 h.g2.c371 b44 (neg2 b48)
  exact u4x4 (d595 v h) (neg2 b49) (neg2 b14) (neg2 b50) (neg2 b13)

theorem d668 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 48 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b7 : v 7 := u5x0 (d667 v h) (neg2 b50) (neg2 b14) (neg2 b48) (neg2 b46)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b47 : ¬ v 47 := u3x1 h.g2.c392 b16 (neg2 b48)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  exact u5x5 (d664 v h) (neg2 b50) (neg2 b5) b47 (neg2 b2) b43

theorem d669 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b46 : v 46 := u4x0 (d652 v h) b29 b35 b43
  have b50 : ¬ v 50 := u4x0 (d668 v h) (neg2 b48) (neg2 b46) b43
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  exact u6x6 (d666 v h) (neg2 b34) (neg2 b28) (neg2 b48) b29 b35 b43

theorem d670 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b46 : v 46 := u4x0 (d652 v h) b29 b35 b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b25 : ¬ v 25 := u4x0 (d665 v h) b29 b35 b43
  have b30 : v 30 := u3x2 h.g2.c432 b25 b29
  have b48 : ¬ v 48 := u4x0 (d669 v h) b29 b35 b43
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b36 : ¬ v 36 := u5x2 (d657 v h) b48 (neg2 b30) b29 b35
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b31 : v 31 := u3x0 h.g3.c468 b35 b36
  have b34 : v 34 := u3x0 h.g3.c495 b35 b36
  have b7 : ¬ v 7 := u4x1 h.g0.c67 (neg2 b2) (neg2 b32) (neg2 b34)
  have b28 : ¬ v 28 := u4x1 h.g1.c280 (neg2 b27) (neg2 b33) (neg2 b34)
  have b44 : ¬ v 44 := u3x1 h.g1.c338 b7 (neg2 b46)
  have b50 : v 50 := u3x2 h.g2.c457 b28 b29
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  exact u4x4 h.g1.c241 (neg2 b19) (neg2 b20) (neg2 b31) (neg2 b32)

theorem d671 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 36 ∨ ¬ v 30 ∨ ¬ v 33 ∨ v 48 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b39 : ¬ v 39 := u4x2 h.g1.c312 (neg2 b33) (neg2 b36) (neg2 b42)
  exact u3x3 h.g3.c520 b39 b41 b48

theorem d672 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 35 ∨ ¬ v 50 ∨ ¬ v 46 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b9 : v 9 := u3x1 h.g2.c341 b7 (neg2 b46)
  have b44 : ¬ v 44 := u3x1 h.g1.c338 b7 (neg2 b46)
  have b49 : v 49 := u3x1 h.g1.c335 b7 (neg2 b46)
  have b26 : ¬ v 26 := u4x2 h.g0.c53 (neg2 b2) (neg2 b9) (neg2 b29)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b30 : v 30 := u3x2 h.g2.c435 b26 b43
  have b31 : ¬ v 31 := u4x2 h.g1.c242 (neg2 b19) (neg2 b21) (neg2 b33)
  have b36 : v 36 := u3x2 h.g3.c468 b31 b35
  have b42 : ¬ v 42 := u6x0 (d671 v h) (neg2 b36) (neg2 b30) (neg2 b33) b48 (neg2 b29)
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b37 : v 37 := u3x0 h.g3.c498 b44 b42
  exact u4x4 (d535 v h) (neg2 b50) (neg2 b49) (neg2 b38) (neg2 b37)

theorem d673 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 35 ∨ ¬ v 50 ∨ ¬ v 46 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u7x0 (d672 v h) b35 (neg2 b50) (neg2 b46) b48 (neg2 b29) b43
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b32 : ¬ v 32 := u4x2 h.g0.c67 (neg2 b2) (neg2 b7) (neg2 b34)
  have b5 : ¬ v 5 := u4x0 h.g0.c70 (neg2 b7) (neg2 b33) (neg2 b34)
  have b36 : v 36 := u3x2 h.g3.c477 b32 b35
  have b9 : v 9 := u3x1 h.g1.c332 b5 (neg2 b46)
  have b44 : ¬ v 44 := u3x1 h.g1.c329 b5 (neg2 b46)
  have b26 : ¬ v 26 := u4x2 h.g0.c53 (neg2 b2) (neg2 b9) (neg2 b29)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b30 : v 30 := u3x2 h.g2.c435 b26 b43
  have b42 : ¬ v 42 := u6x0 (d671 v h) (neg2 b36) (neg2 b30) (neg2 b33) b48 (neg2 b29)
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b37 : v 37 := u3x0 h.g3.c498 b44 b42
  exact u4x4 h.g1.c256 (neg2 b19) (neg2 b20) (neg2 b37) (neg2 b38)

theorem d674 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 42 ∨ v 44 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b37 : v 37 := u3x0 h.g3.c498 b44 b42
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  exact u4x4 h.g1.c256 (neg2 b19) (neg2 b20) (neg2 b37) (neg2 b38)

theorem d675 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 30 ∨ v 44 ∨ v 35 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b27 : ¬ v 27 := u4x0 h.g1.c282 (neg2 b30) (neg2 b33) (neg2 b36)
  have b42 : ¬ v 42 := u6x0 (d671 v h) (neg2 b36) (neg2 b30) (neg2 b33) b48 (neg2 b29)
  have b47 : v 47 := u3x1 h.g2.c442 b27 b48
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b37 : v 37 := u3x0 h.g3.c498 b44 b42
  have b50 : ¬ v 50 := u4x0 (d674 v h) b42 b44 b43
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b18 : ¬ v 18 := u4x1 h.g0.c209 (neg2 b16) (neg2 b34) (neg2 b36)
  have b14 : v 14 := u3x0 h.g2.c381 b43 b18
  have b13 : v 13 := u3x0 h.g2.c375 (neg2 b47) b18
  exact u4x4 h.g0.c211 (neg2 b13) (neg2 b14) (neg2 b37) (neg2 b38)

theorem d676 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 30 ∨ ¬ v 33 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x3 h.g1.c301 (neg2 b31) (neg2 b32) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g1.c302 (neg2 b31) (neg2 b33) (neg2 b37)
  have b42 : v 42 := u3x2 h.g3.c507 b38 b43
  have b41 : v 41 := u3x1 h.g3.c520 b39 b48
  exact u4x4 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b41) (neg2 b42)

theorem d677 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 44 ∨ v 35 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b36 : ¬ v 36 := u7x0 (d675 v h) (neg2 b30) b44 b35 b48 (neg2 b29) b43
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b31 : v 31 := u3x0 h.g3.c468 b35 b36
  have b34 : v 34 := u3x0 h.g3.c495 b35 b36
  have b37 : ¬ v 37 := u8x0 (d676 v h) (neg2 b31) (neg2 b32) (neg2 b30) (neg2 b33) b48 (neg2 b29) b43
  have b46 : v 46 := u3x2 h.g3.c496 b37 b44
  have b42 : v 42 := u3x2 h.g3.c498 b37 b44
  have b50 : ¬ v 50 := u7x2 (d673 v h) (neg2 b34) b35 (neg2 b46) b48 (neg2 b29) b43
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b39 : v 39 := u3x0 h.g3.c520 b41 b48
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  exact u4x4 h.g1.c310 (neg2 b33) (neg2 b34) (neg2 b39) (neg2 b40)

theorem d678 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 30 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b35 : ¬ v 35 := u4x3 h.g1.c278 (neg2 b26) (neg2 b29) (neg2 b32)
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b31 : v 31 := u3x0 h.g3.c468 b35 b36
  have b34 : v 34 := u3x0 h.g3.c495 b35 b36
  have b25 : ¬ v 25 := u4x0 h.g1.c271 (neg2 b26) (neg2 b31) (neg2 b32)
  have b28 : ¬ v 28 := u4x1 h.g1.c277 (neg2 b26) (neg2 b32) (neg2 b34)
  have b44 : v 44 := u3x1 h.g2.c426 b25 b30
  have b49 : v 49 := u3x1 h.g2.c453 b28 b30
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b19 : ¬ v 19 := u4x0 h.g1.c242 (neg2 b21) (neg2 b31) (neg2 b33)
  have b46 : ¬ v 46 := u3x2 h.g1.c320 b2 (neg2 b44)
  exact u3x3 h.g2.c400 b19 (neg2 b49) b46

theorem d679 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 36 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b33) (neg2 b36)
  exact u3x3 h.g1.c321 b2 (neg2 b44) b11

theorem d680 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ v 30 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u5x0 (d678 v h) b30 b48 (neg2 b29) b43
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b44 : ¬ v 44 := u5x0 (d679 v h) (neg2 b32) (neg2 b33) (neg2 b36) b48
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  have b31 : ¬ v 31 := u4x2 h.g1.c271 (neg2 b25) (neg2 b26) (neg2 b32)
  have b46 : v 46 := u3x2 h.g2.c460 b31 b44
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b9 : ¬ v 9 := u4x1 h.g0.c53 (neg2 b2) (neg2 b26) (neg2 b29)
  exact u3x3 h.g1.c332 b5 b9 (neg2 b46)

theorem d681 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 45 ∨ ¬ v 33 ∨ ¬ v 36 ∨ v 30 ∨ v 48 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  have b3 : v 3 := u3x0 h.g2.c344 b44 (neg2 b45)
  have b10 : ¬ v 10 := u4x1 h.g0.c124 (neg2 b3) (neg2 b25) (neg2 b29)
  have b6 : v 6 := u3x0 h.g2.c359 b10 (neg2 b45)
  have b8 : v 8 := u3x0 h.g2.c368 b10 (neg2 b45)
  have b28 : ¬ v 28 := u4x3 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b25)
  have b49 : v 49 := u3x1 h.g2.c453 b28 b30
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b24 : ¬ v 24 := u4x1 h.g1.c252 (neg2 b21) (neg2 b33) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b21)
  exact u3x3 h.g2.c399 b19 b44 b24

theorem d682 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 30 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u5x0 (d678 v h) b30 b48 (neg2 b29) b43
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b32 : ¬ v 32 := u6x0 (d680 v h) (neg2 b33) b30 b48 (neg2 b29) b43
  have b45 : v 45 := u3x2 h.g3.c469 b32 b43
  have b44 : v 44 := u7x0 (d681 v h) (neg2 b45) (neg2 b33) (neg2 b36) b30 b48 (neg2 b29)
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b33) (neg2 b36)
  have b2 : v 2 := u3x0 h.g1.c321 (neg2 b44) b11
  have b7 : v 7 := u3x0 h.g1.c339 (neg2 b44) b11
  have b28 : ¬ v 28 := u4x3 h.g0.c52 (neg2 b2) (neg2 b7) (neg2 b26)
  have b49 : v 49 := u3x1 h.g2.c453 b28 b30
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b24 : ¬ v 24 := u4x1 h.g1.c252 (neg2 b21) (neg2 b33) (neg2 b36)
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  exact u3x3 h.g2.c408 b20 b43 b24

theorem d683 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b38 : ¬ v 38 := u5x4 (d575 v h) (neg2 b29) b43 (neg2 b35) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c315 (neg2 b35) (neg2 b36) (neg2 b41)
  exact u3x3 h.g3.c507 b38 b43 b42

theorem d684 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 21 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 39 ∨ v 41 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u3x0 h.g2.c408 b43 b24
  have b19 : v 19 := u3x0 h.g2.c402 (neg2 b49) b24
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  have b46 : ¬ v 46 := u3x2 h.g1.c320 b2 (neg2 b44)
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  exact u4x4 h.g1.c257 (neg2 b19) (neg2 b21) (neg2 b37) (neg2 b39)

theorem d685 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 49 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 39 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : v 24 := u8x0 (d684 v h) (neg2 b21) (neg2 b49) (neg2 b5) (neg2 b44) (neg2 b39) b41 b43
  have b11 : ¬ v 11 := u4x1 h.g0.c42 (neg2 b5) (neg2 b21) (neg2 b24)
  have b42 : ¬ v 42 := u4x3 h.g1.c267 (neg2 b21) (neg2 b24) (neg2 b39)
  have b2 : v 2 := u3x0 h.g1.c321 (neg2 b44) b11
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  exact u4x4 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b38) (neg2 b39)

theorem d686 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 44 ∨ v 41 ∨ v 48 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b39 : v 39 := u3x0 h.g3.c520 b41 b48
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  exact u7x7 (d685 v h) (neg2 b21) (neg2 b49) b43 (neg2 b5) (neg2 b44) (neg2 b39) b41

theorem d687 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 30 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u5x0 (d678 v h) b30 b48 (neg2 b29) b43
  have b33 : ¬ v 33 := u5x0 (d682 v h) b30 b48 (neg2 b29) b43
  have b35 : v 35 := u3x1 h.g3.c484 b33 b48
  have b41 : ¬ v 41 := u5x0 (d683 v h) (neg2 b35) (neg2 b36) (neg2 b29) b43
  have b39 : v 39 := u3x0 h.g3.c520 b41 b48
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b32 : ¬ v 32 := u4x2 h.g1.c278 (neg2 b26) (neg2 b29) (neg2 b35)
  have b45 : v 45 := u3x2 h.g3.c469 b32 b43
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b49 : ¬ v 49 := u5x0 (d686 v h) (neg2 b44) b41 b48 b43
  have b8 : v 8 := u3x0 h.g2.c362 b49 (neg2 b45)
  have b28 : v 28 := u3x0 h.g2.c453 b49 b30
  have b10 : ¬ v 10 := u4x1 h.g0.c133 (neg2 b8) (neg2 b28) (neg2 b29)
  have b6 : v 6 := u3x0 h.g2.c359 b10 (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c350 b10 (neg2 b45)
  have b7 : ¬ v 7 := u4x1 h.g0.c10 (neg2 b5) (neg2 b6) (neg2 b8)
  have b37 : ¬ v 37 := u4x2 h.g0.c152 (neg2 b3) (neg2 b6) (neg2 b39)
  have b46 : ¬ v 46 := u3x2 h.g1.c338 b7 (neg2 b44)
  exact u3x3 h.g3.c502 b37 b41 b46

theorem d688 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b33 : ¬ v 33 := u5x0 (d682 v h) b30 b48 (neg2 b29) b43
  have b35 : v 35 := u3x1 h.g3.c484 b33 b48
  have b32 : ¬ v 32 := u4x2 h.g1.c278 (neg2 b26) (neg2 b29) (neg2 b35)
  have b45 : v 45 := u3x2 h.g3.c469 b32 b43
  have b44 : ¬ v 44 := u5x0 (d687 v h) b30 b48 (neg2 b29) b43
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  have b3 : v 3 := u3x0 h.g2.c344 b44 (neg2 b45)
  have b31 : ¬ v 31 := u4x2 h.g1.c274 (neg2 b25) (neg2 b29) (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g0.c124 (neg2 b3) (neg2 b25) (neg2 b29)
  have b46 : v 46 := u3x2 h.g2.c460 b31 b44
  have b6 : v 6 := u3x0 h.g2.c359 b10 (neg2 b45)
  have b8 : v 8 := u3x0 h.g2.c368 b10 (neg2 b45)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b9 : ¬ v 9 := u4x1 h.g0.c53 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : v 5 := u3x0 h.g1.c332 b9 (neg2 b46)
  have b7 : v 7 := u3x0 h.g2.c341 b9 (neg2 b46)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d689 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 30 ∨ v 43 ∨ v 48 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u6x2 (d677 v h) (neg2 b30) b44 b48 (neg2 b29) b43
  have b36 : ¬ v 36 := u4x3 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35)
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b31 : v 31 := u3x0 h.g2.c462 b44 b36
  have b26 : ¬ v 26 := u4x0 h.g1.c278 (neg2 b29) (neg2 b32) (neg2 b35)
  have b25 : ¬ v 25 := u4x0 h.g1.c274 (neg2 b29) (neg2 b31) (neg2 b35)
  have b45 : v 45 := u3x2 h.g2.c433 b26 b43
  have b46 : v 46 := u3x2 h.g2.c424 b25 b44
  have b3 : v 3 := u3x0 h.g2.c344 b44 (neg2 b45)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b10 : ¬ v 10 := u4x1 h.g0.c139 (neg2 b3) (neg2 b31) (neg2 b35)
  have b9 : ¬ v 9 := u5x2 (d563 v h) (neg2 b29) (neg2 b35) (neg2 b2) b43
  have b6 : v 6 := u3x0 h.g2.c359 b10 (neg2 b45)
  have b8 : v 8 := u3x0 h.g2.c368 b10 (neg2 b45)
  have b5 : v 5 := u3x0 h.g1.c332 b9 (neg2 b46)
  have b7 : v 7 := u3x0 h.g2.c341 b9 (neg2 b46)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d691 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 46 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b30 : v 30 := u4x0 (d688 v h) b48 (neg2 b29) b43
  have b44 : v 44 := u5x0 (d689 v h) (neg2 b30) b43 b48 (neg2 b29)
  have b7 : v 7 := u3x0 h.g1.c338 (neg2 b44) (neg2 b46)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b41 : v 41 := u5x2 (d686 v h) (neg2 b49) (neg2 b44) b48 b43
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b42 : ¬ v 42 := u4x3 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b41)
  have b50 : ¬ v 50 := u3x2 h.g2.c407 b20 b43
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b35 : ¬ v 35 := u5x2 (d575 v h) (neg2 b29) b43 (neg2 b41) (neg2 b38)
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  exact u4x4 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b33) (neg2 b34)

theorem d692 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 49 ∨ ¬ v 46 ∨ ¬ v 44 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b40 : v 40 := u3x0 h.g3.c525 b49 b42
  exact u5x5 (d539 v h) (neg2 b46) (neg2 b44) b49 (neg2 b40) (neg2 b38)

theorem d693 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b30 : v 30 := u4x0 (d688 v h) b48 (neg2 b29) b43
  have b44 : v 44 := u5x0 (d689 v h) (neg2 b30) b43 b48 (neg2 b29)
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b7 : v 7 := u3x0 h.g1.c338 (neg2 b44) (neg2 b46)
  have b49 : ¬ v 49 := u5x0 (d691 v h) (neg2 b46) b48 (neg2 b29) b43
  have b42 : v 42 := u5x0 (d692 v h) b49 (neg2 b46) (neg2 b44) b43
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b39 : v 39 := u3x0 h.g3.c520 b41 b48
  have b40 : ¬ v 40 := u4x3 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b39)
  have b50 : v 50 := u3x2 h.g3.c529 b40 b41
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b21 : ¬ v 21 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20)
  have b23 : v 23 := u3x1 h.g2.c421 b21 b48
  have b35 : ¬ v 35 := u5x4 (d544 v h) (neg2 b29) (neg2 b23) (neg2 b20) b43
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b34 : ¬ v 34 := u7x0 (d673 v h) b35 (neg2 b50) (neg2 b46) b48 (neg2 b29) b43
  have b36 : ¬ v 36 := u4x1 h.g1.c312 (neg2 b33) (neg2 b39) (neg2 b42)
  exact u3x3 h.g3.c495 b34 b35 b36

theorem d694 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 33 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b30 : v 30 := u4x0 (d688 v h) b48 (neg2 b29) b43
  have b44 : v 44 := u5x0 (d689 v h) (neg2 b30) b43 b48 (neg2 b29)
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b36 : ¬ v 36 := u6x1 (d671 v h) (neg2 b42) (neg2 b30) (neg2 b33) b48 (neg2 b29)
  have b39 : v 39 := u3x0 h.g3.c520 b41 b48
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b11 : ¬ v 11 := u4x1 h.g0.c87 (neg2 b5) (neg2 b39) (neg2 b42)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b5) (neg2 b32) (neg2 b33)
  exact u3x3 h.g1.c321 b2 (neg2 b44) b11

theorem d695 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 40 ∨ v 49 ∨ ¬ v 38 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b34 : v 34 := u3x0 h.g3.c489 b49 b36
  exact u4x4 h.g1.c307 (neg2 b32) (neg2 b34) (neg2 b38) (neg2 b40)

theorem d696 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 42 ∨ ¬ v 33 ∨ ¬ v 5 ∨ ¬ v 44 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b40 : v 40 := u3x0 h.g3.c525 b49 b42
  have b36 : v 36 := u5x0 (d695 v h) (neg2 b40) b49 (neg2 b38) b43
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b33) (neg2 b36)
  have b2 : v 2 := u3x0 h.g1.c321 (neg2 b44) b11
  have b7 : v 7 := u3x0 h.g1.c339 (neg2 b44) b11
  exact u4x4 h.g0.c82 (neg2 b2) (neg2 b7) (neg2 b38) (neg2 b40)

theorem d697 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 48 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b46 : ¬ v 46 := u4x0 (d693 v h) b48 (neg2 b29) b43
  have b30 : v 30 := u4x0 (d688 v h) b48 (neg2 b29) b43
  have b44 : v 44 := u5x0 (d689 v h) (neg2 b30) b43 b48 (neg2 b29)
  have b5 : v 5 := u3x0 h.g1.c328 (neg2 b44) b48
  have b42 : ¬ v 42 := u5x0 (d694 v h) (neg2 b33) b48 (neg2 b29) b43
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b49 : v 49 := u6x0 (d696 v h) b42 (neg2 b33) (neg2 b5) (neg2 b44) b43
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b41 : v 41 := u5x2 (d686 v h) (neg2 b49) (neg2 b44) b48 b43
  have b19 : v 19 := u3x0 h.g2.c400 (neg2 b49) b46
  have b35 : ¬ v 35 := u5x2 (d575 v h) (neg2 b29) b43 (neg2 b41) (neg2 b38)
  exact u5x5 (d574 v h) b35 b48 (neg2 b21) (neg2 b19) b46

theorem d698 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 29 ∨ ¬ v 49 ∨ ¬ v 38 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b30 : v 30 := u4x0 (d688 v h) b48 (neg2 b29) b43
  have b33 : ¬ v 33 := u4x0 (d697 v h) b48 (neg2 b29) b43
  have b44 : v 44 := u5x0 (d689 v h) (neg2 b30) b43 b48 (neg2 b29)
  have b35 : v 35 := u3x1 h.g3.c484 b33 b48
  have b41 : v 41 := u5x2 (d686 v h) (neg2 b49) (neg2 b44) b48 b43
  exact u5x5 (d575 v h) (neg2 b29) b43 (neg2 b35) (neg2 b41) (neg2 b38)

theorem d700 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 38 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr z))
  have b39 : v 39 := u3x0 h.g3.c522 b41 b42
  have b37 : v 37 := u3x0 h.g3.c504 b41 b42
  have b40 : v 40 := u3x0 h.g3.c531 b41 b42
  exact u4x4 (d564 v h) (neg2 b40) (neg2 b37) (neg2 b39) (neg2 b38)

theorem d701 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b41 : v 41 := u3x0 (d700 v h) (neg2 b38) b42
  have b48 : v 48 := u5x0 (d698 v h) (neg2 b29) (neg2 b49) (neg2 b38) b43
  have b35 : ¬ v 35 := u5x2 (d575 v h) (neg2 b29) b43 (neg2 b41) (neg2 b38)
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b17 : ¬ v 17 := u4x1 h.g0.c218 (neg2 b14) (neg2 b38) (neg2 b41)
  have b13 : v 13 := u3x0 h.g2.c377 b17 (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c395 b17 (neg2 b48)
  have b50 : ¬ v 50 := u4x2 (d595 v h) (neg2 b49) (neg2 b14) (neg2 b13)
  have b37 : ¬ v 37 := u4x2 h.g0.c211 (neg2 b13) (neg2 b14) (neg2 b38)
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b44 : v 44 := u3x1 h.g3.c498 b37 b42
  have b31 : ¬ v 31 := u4x2 h.g0.c198 (neg2 b13) (neg2 b16) (neg2 b34)
  have b7 : v 7 := u3x0 h.g1.c337 (neg2 b44) b50
  have b46 : v 46 := u3x2 h.g3.c466 b31 b35
  have b2 : ¬ v 2 := u4x0 h.g0.c22 (neg2 b7) (neg2 b14) (neg2 b16)
  exact u3x3 h.g1.c317 b2 b43 (neg2 b46)

theorem d702 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c392 (neg2 b47) (neg2 b48)
  exact u4x4 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14) (neg2 b16)

theorem d703 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 42 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b41 : v 41 := u3x0 (d700 v h) (neg2 b38) b42
  have b29 : ¬ v 29 := u4x0 (d701 v h) (neg2 b49) b42 b43
  have b46 : v 46 := u4x2 (d649 v h) (neg2 b41) b43 b29
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b9 : ¬ v 9 := u4x1 h.g0.c83 (neg2 b2) (neg2 b38) (neg2 b41)
  have b5 : v 5 := u3x0 h.g1.c332 b9 (neg2 b46)
  have b7 : v 7 := u3x0 h.g2.c341 b9 (neg2 b46)
  have b39 : ¬ v 39 := u4x3 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b38)
  have b47 : v 47 := u3x1 h.g3.c516 b39 b42
  have b48 : ¬ v 48 := u5x0 (d702 v h) (neg2 b47) (neg2 b7) (neg2 b2) b43
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b21 : v 21 := u3x0 h.g2.c418 (neg2 b49) b48
  have b28 : ¬ v 28 := u4x3 h.g0.c55 (neg2 b5) (neg2 b7) (neg2 b27)
  have b20 : ¬ v 20 := u4x2 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b21)
  have b50 : v 50 := u3x2 h.g2.c457 b28 b29
  exact u3x3 h.g2.c407 b20 b43 (neg2 b50)

theorem d704 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr z)
  have b38 : v 38 := u3x0 h.g3.c507 b43 b42
  have b41 : v 41 := u3x0 (d700 v h) (neg2 b38) b42
  have b49 : ¬ v 49 := u3x0 (d703 v h) b42 b43
  have b40 : v 40 := u3x0 h.g3.c525 b49 b42
  have b46 : ¬ v 46 := u5x0 (d567 v h) b49 (neg2 b41) (neg2 b38) (neg2 b40)
  have b47 : ¬ v 47 := u5x2 (d610 v h) b46 b49 (neg2 b41) (neg2 b40)
  have b29 : v 29 := u4x3 (d649 v h) (neg2 b41) b43 b46
  have b39 : v 39 := u3x0 h.g3.c516 b47 b42
  have b26 : ¬ v 26 := u4x0 h.g1.c293 (neg2 b29) (neg2 b38) (neg2 b41)
  have b45 : v 45 := u3x2 h.g2.c433 b26 b43
  have b8 : v 8 := u3x0 h.g2.c362 b49 (neg2 b45)
  have b6 : v 6 := u3x0 h.g2.c353 b47 (neg2 b45)
  exact u4x4 h.g0.c160 (neg2 b6) (neg2 b8) (neg2 b39) (neg2 b40)

theorem d706 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 38 ∨ v 47 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b21 : v 21 := u3x0 h.g2.c416 b47 (neg2 b50)
  exact u4x4 h.g1.c261 (neg2 b20) (neg2 b21) (neg2 b38) (neg2 b39)

theorem d710 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 46 ∨ v 47 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b29 : v 29 := u4x3 (d649 v h) (neg2 b41) b43 b46
  have b27 : ¬ v 27 := u4x0 h.g1.c296 (neg2 b29) (neg2 b39) (neg2 b41)
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  exact u3x3 h.g2.c444 b27 b47 b30

theorem d711 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 21 ∨ ¬ v 6 ∨ v 47 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u5x0 (d710 v h) b46 b47 (neg2 b39) b43
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  have b3 : ¬ v 3 := u4x0 h.g0.c152 (neg2 b6) (neg2 b37) (neg2 b39)
  have b19 : ¬ v 19 := u4x0 h.g1.c257 (neg2 b21) (neg2 b37) (neg2 b39)
  have b10 : v 10 := u3x1 h.g2.c349 b3 b46
  have b23 : v 23 := u3x1 h.g2.c403 b19 b46
  exact u4x4 h.g0.c116 (neg2 b6) (neg2 b10) (neg2 b21) (neg2 b23)

theorem d712 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 6 ∨ v 47 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b21 : v 21 := u3x0 h.g2.c416 b47 (neg2 b50)
  have b46 : v 46 := u6x0 (d711 v h) (neg2 b21) (neg2 b6) b47 (neg2 b39) b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  exact u5x5 (d664 v h) (neg2 b50) (neg2 b5) b47 (neg2 b2) b43

theorem d713 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 47 ∨ ¬ v 39 ∨ ¬ v 45 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u3x0 h.g2.c353 b47 (neg2 b45)
  have b10 : ¬ v 10 := u4x1 h.g0.c161 (neg2 b6) (neg2 b39) (neg2 b41)
  have b46 : v 46 := u5x1 (d710 v h) (neg2 b41) b47 (neg2 b39) b43
  have b8 : v 8 := u3x0 h.g2.c368 b10 (neg2 b45)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b9 : ¬ v 9 := u4x1 h.g0.c86 (neg2 b5) (neg2 b39) (neg2 b41)
  have b7 : ¬ v 7 := u4x1 h.g0.c10 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u3x3 h.g2.c341 b7 b9 (neg2 b46)

theorem d714 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 50 ∨ v 47 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b38 : ¬ v 38 := u4x2 h.g0.c81 (neg2 b2) (neg2 b5) (neg2 b39)
  have b45 : v 45 := u3x2 h.g3.c505 b38 b43
  have b6 : v 6 := u3x0 h.g2.c353 b47 (neg2 b45)
  have b41 : ¬ v 41 := u5x0 (d713 v h) b47 (neg2 b39) (neg2 b45) b43
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b8 : ¬ v 8 := u4x1 h.g0.c160 (neg2 b6) (neg2 b39) (neg2 b40)
  have b7 : ¬ v 7 := u4x1 h.g0.c85 (neg2 b5) (neg2 b39) (neg2 b40)
  have b10 : v 10 := u3x1 h.g2.c368 b8 (neg2 b45)
  have b9 : v 9 := u3x1 h.g2.c340 b7 b50
  exact u4x4 h.g0.c11 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d715 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 47 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b46 : ¬ v 46 := u5x0 (d714 v h) b50 b47 (neg2 b39) b43
  have b41 : ¬ v 41 := u5x0 (d710 v h) b46 b47 (neg2 b39) b43
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b38 : ¬ v 38 := u4x3 (d564 v h) (neg2 b40) (neg2 b37) (neg2 b39)
  have b45 : v 45 := u3x2 h.g3.c505 b38 b43
  have b6 : v 6 := u3x0 h.g2.c353 b47 (neg2 b45)
  have b21 : ¬ v 21 := u6x1 (d711 v h) b46 (neg2 b6) b47 (neg2 b39) b43
  have b8 : ¬ v 8 := u4x1 h.g0.c160 (neg2 b6) (neg2 b39) (neg2 b40)
  have b24 : v 24 := u3x2 h.g2.c417 b21 b47
  have b49 : v 49 := u3x1 h.g2.c362 b8 (neg2 b45)
  have b19 : ¬ v 19 := u4x0 h.g1.c260 (neg2 b24) (neg2 b37) (neg2 b42)
  exact u3x3 h.g2.c400 b19 (neg2 b49) b46

theorem d716 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 47 ∨ v 43 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b38 : ¬ v 38 := u5x1 (d706 v h) (neg2 b50) b47 (neg2 b39) b43
  have b6 : ¬ v 6 := u5x1 (d712 v h) (neg2 b50) b47 (neg2 b39) b43
  have b45 : v 45 := u3x2 h.g3.c505 b38 b43
  exact u3x3 h.g2.c353 b6 b47 (neg2 b45)

theorem d717 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b50 : v 50 := u4x0 (d715 v h) b47 (neg2 b39) b43
  exact u4x4 (d716 v h) (neg2 b50) b47 b43 (neg2 b39)

theorem d719 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 13 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b18 : ¬ v 18 := u4x1 h.g0.c215 (neg2 b13) (neg2 b37) (neg2 b42)
  have b14 : v 14 := u3x0 h.g2.c381 b43 b18
  have b36 : ¬ v 36 := u4x1 h.g1.c305 (neg2 b31) (neg2 b37) (neg2 b42)
  have b32 : ¬ v 32 := u4x3 h.g0.c196 (neg2 b13) (neg2 b14) (neg2 b31)
  exact u3x3 h.g3.c471 b32 b43 b36

theorem d720 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 13 ∨ v 46 ∨ ¬ v 20 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b18 : ¬ v 18 := u4x1 h.g0.c215 (neg2 b13) (neg2 b37) (neg2 b42)
  have b14 : v 14 := u3x0 h.g2.c381 b43 b18
  have b19 : ¬ v 19 := u4x2 h.g0.c166 (neg2 b13) (neg2 b14) (neg2 b20)
  have b23 : v 23 := u3x1 h.g2.c403 b19 b46
  have b31 : ¬ v 31 := u4x0 (d719 v h) (neg2 b37) (neg2 b13) b43
  have b35 : v 35 := u3x1 h.g3.c466 b31 b46
  have b29 : ¬ v 29 := u5x0 (d544 v h) (neg2 b23) (neg2 b20) b43 (neg2 b35)
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b30 : ¬ v 30 := u4x1 h.g1.c290 (neg2 b25) (neg2 b37) (neg2 b42)
  have b26 : ¬ v 26 := u4x3 h.g0.c181 (neg2 b13) (neg2 b14) (neg2 b25)
  exact u3x3 h.g2.c441 b26 b29 b30

theorem d721 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b37 : ¬ v 37 := u5x0 (d720 v h) (neg2 b13) b46 (neg2 b20) b43
  have b41 : v 41 := u3x1 h.g3.c502 b37 b46
  have b29 : v 29 := u4x3 (d649 v h) (neg2 b41) b43 b46
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b48 : v 48 := u4x1 (d688 v h) b30 (neg2 b29) b43
  have b23 : ¬ v 23 := u4x1 h.g1.c233 (neg2 b20) (neg2 b26) (neg2 b29)
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b19 : v 19 := u3x0 h.g2.c404 b23 (neg2 b50)
  exact u4x4 h.g0.c166 (neg2 b13) (neg2 b14) (neg2 b19) (neg2 b20)

theorem d722 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 39 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u3x0 (d717 v h) (neg2 b39) b43
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b46 : v 46 := u4x0 (d721 v h) (neg2 b50) (neg2 b47) b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b48 : ¬ v 48 := u4x1 (d668 v h) (neg2 b50) (neg2 b46) b43
  have b29 : ¬ v 29 := u4x2 (d693 v h) (neg2 b46) b48 b43
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b30 : ¬ v 30 := u4x1 h.g1.c297 (neg2 b27) (neg2 b39) (neg2 b42)
  have b25 : v 25 := u3x0 h.g2.c432 b29 b30
  have b26 : v 26 := u3x0 h.g2.c441 b29 b30
  have b19 : ¬ v 19 := u4x0 h.g0.c226 (neg2 b20) (neg2 b25) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  have b44 : v 44 := u3x1 h.g2.c398 b19 (neg2 b50)
  exact u3x3 h.g1.c329 b5 (neg2 b44) (neg2 b46)

theorem d725 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 50 ∨ ¬ v 47 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b48 : v 48 := u4x1 (d693 v h) (neg2 b46) (neg2 b29) b43
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b7 : ¬ v 7 := u5x2 (d702 v h) (neg2 b48) (neg2 b47) (neg2 b2) b43
  have b9 : v 9 := u3x1 h.g2.c340 b7 b50
  have b35 : ¬ v 35 := u5x1 (d563 v h) (neg2 b29) (neg2 b9) (neg2 b2) b43
  have b26 : ¬ v 26 := u4x2 h.g0.c53 (neg2 b2) (neg2 b9) (neg2 b29)
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b30 : v 30 := u3x2 h.g2.c435 b26 b43
  have b32 : ¬ v 32 := u4x2 h.g0.c202 (neg2 b14) (neg2 b16) (neg2 b34)
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b36 : v 36 := u3x2 h.g3.c477 b32 b35
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  exact u4x4 h.g1.c314 (neg2 b34) (neg2 b36) (neg2 b40) (neg2 b42)

theorem d726 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 28 ∨ ¬ v 35 ∨ ¬ v 16 ∨ v 50 ∨ ¬ v 2 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b18 : ¬ v 18 := u4x1 h.g0.c194 (neg2 b16) (neg2 b28) (neg2 b30)
  have b40 : ¬ v 40 := u4x2 h.g1.c299 (neg2 b28) (neg2 b30) (neg2 b42)
  have b14 : v 14 := u3x0 h.g2.c381 b43 b18
  have b41 : v 41 := u3x1 h.g3.c529 b40 b50
  have b7 : ¬ v 7 := u4x1 h.g0.c22 (neg2 b2) (neg2 b14) (neg2 b16)
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b9 : v 9 := u3x1 h.g2.c340 b7 b50
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b9) (neg2 b32) (neg2 b35)

theorem d727 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 47 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b29 : ¬ v 29 := u5x0 (d725 v h) b50 (neg2 b47) (neg2 b46) b43
  have b35 : v 35 := u3x1 (d670 v h) b29 b43
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b30 : ¬ v 30 := u7x0 (d726 v h) (neg2 b28) (neg2 b35) (neg2 b16) b50 (neg2 b2) b43
  have b25 : v 25 := u3x0 h.g2.c432 b29 b30
  have b26 : v 26 := u3x0 h.g2.c441 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b13 : ¬ v 13 := u4x0 h.g0.c183 (neg2 b16) (neg2 b25) (neg2 b28)
  have b5 : ¬ v 5 := u4x1 h.g0.c51 (neg2 b2) (neg2 b26) (neg2 b27)
  have b18 : v 18 := u3x2 h.g2.c375 b13 (neg2 b47)
  have b9 : v 9 := u3x1 h.g1.c332 b5 (neg2 b46)
  have b40 : ¬ v 40 := u4x2 h.g0.c224 (neg2 b16) (neg2 b18) (neg2 b42)
  have b32 : ¬ v 32 := u4x2 h.g0.c68 (neg2 b2) (neg2 b9) (neg2 b35)
  have b41 : v 41 := u3x1 h.g3.c529 b40 b50
  have b36 : v 36 := u3x2 h.g3.c471 b32 b43
  exact u4x4 h.g1.c315 (neg2 b35) (neg2 b36) (neg2 b41) (neg2 b42)

theorem d728 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b39 : ¬ v 39 := u3x1 (d722 v h) (neg2 b50) b43
  have b48 : ¬ v 48 := u4x1 (d668 v h) (neg2 b50) (neg2 b46) b43
  have b41 : v 41 := u3x1 h.g3.c520 b39 b48
  have b29 : ¬ v 29 := u4x2 (d693 v h) (neg2 b46) b48 b43
  have b35 : v 35 := u3x1 (d670 v h) b29 b43
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b23 : ¬ v 23 := u5x1 (d642 v h) (neg2 b35) (neg2 b42) (neg2 b41) b43
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b21 : v 21 := u3x0 h.g2.c422 b23 (neg2 b50)
  have b9 : ¬ v 9 := u4x1 h.g0.c68 (neg2 b2) (neg2 b32) (neg2 b35)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b20) (neg2 b21)
  exact u3x3 h.g1.c332 b5 b9 (neg2 b46)

theorem d729 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b50 : ¬ v 50 := u3x0 (d728 v h) (neg2 b46) b43
  have b47 : ¬ v 47 := u4x1 (d727 v h) b50 (neg2 b46) b43
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b33 : v 33 := u3x0 h.g3.c480 b47 b36
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32) (neg2 b33)

theorem d730 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u3x0 (d729 v h) (neg2 b46) b43
  have b50 : ¬ v 50 := u3x0 (d728 v h) (neg2 b46) b43
  have b47 : ¬ v 47 := u4x1 (d727 v h) b50 (neg2 b46) b43
  have b39 : ¬ v 39 := u3x1 (d717 v h) b47 b43
  have b48 : v 48 := u3x2 h.g3.c514 b39 b47
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b35 : v 35 := u3x1 (d670 v h) b29 b43
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b41 : ¬ v 41 := u4x2 h.g1.c315 (neg2 b35) (neg2 b36) (neg2 b42)
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b30 : ¬ v 30 := u4x1 h.g1.c299 (neg2 b28) (neg2 b40) (neg2 b42)
  have b25 : v 25 := u3x0 h.g2.c432 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  exact u6x6 (d661 v h) (neg2 b27) (neg2 b48) (neg2 b25) (neg2 b46) b29 b43

theorem d731 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : v 29 := u3x0 (d730 v h) (neg2 b46) b43
  have b50 : ¬ v 50 := u3x0 (d728 v h) (neg2 b46) b43
  have b47 : ¬ v 47 := u4x1 (d727 v h) b50 (neg2 b46) b43
  have b39 : ¬ v 39 := u3x1 (d717 v h) b47 b43
  have b48 : v 48 := u3x2 h.g3.c514 b39 b47
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b9 : ¬ v 9 := u5x2 (d563 v h) (neg2 b29) (neg2 b35) (neg2 b2) b43
  have b17 : ¬ v 17 := u5x1 (d555 v h) (neg2 b29) (neg2 b14) b43 (neg2 b35)
  have b7 : v 7 := u3x0 h.g2.c341 b9 (neg2 b46)
  have b16 : v 16 := u3x0 h.g2.c395 b17 (neg2 b48)
  exact u4x4 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14) (neg2 b16)

theorem d732 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr z)
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b2 : v 2 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b50 : ¬ v 50 := u3x0 (d728 v h) (neg2 b46) b43
  have b47 : ¬ v 47 := u4x1 (d727 v h) b50 (neg2 b46) b43
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b36 : v 36 := u3x0 (d729 v h) (neg2 b46) b43
  have b29 : v 29 := u3x0 (d730 v h) (neg2 b46) b43
  have b35 : ¬ v 35 := u3x0 (d731 v h) (neg2 b46) b43
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b40 : ¬ v 40 := u4x2 h.g1.c314 (neg2 b34) (neg2 b36) (neg2 b42)
  have b41 : v 41 := u3x1 h.g3.c529 b40 b50
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b27 : v 27 := u3x0 h.g2.c444 b47 b30
  exact u4x4 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d733 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 2 ∨ v 50 ∨ ¬ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b48 : v 48 := u4x1 (d688 v h) b30 (neg2 b29) b43
  have b9 : ¬ v 9 := u4x1 h.g0.c53 (neg2 b2) (neg2 b26) (neg2 b29)
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b7 : v 7 := u3x0 h.g2.c340 b9 b50
  have b17 : ¬ v 17 := u4x1 h.g0.c188 (neg2 b14) (neg2 b26) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  exact u3x3 h.g2.c395 b16 b17 (neg2 b48)

theorem d734 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 34 ∨ v 50 ∨ ¬ v 31 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  exact u4x4 h.g1.c303 (neg2 b31) (neg2 b34) (neg2 b37) (neg2 b40)

theorem d735 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b29 : v 29 := u3x0 (d670 v h) b35 b43
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b41 : v 41 := u5x0 (d734 v h) (neg2 b34) b50 (neg2 b31) b46
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b48 : v 48 := u4x1 (d688 v h) b30 (neg2 b29) b43
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b17 : ¬ v 17 := u4x1 h.g0.c188 (neg2 b14) (neg2 b26) (neg2 b29)
  have b13 : v 13 := u3x0 h.g2.c377 b17 (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c395 b17 (neg2 b48)
  exact u4x4 h.g0.c198 (neg2 b13) (neg2 b16) (neg2 b31) (neg2 b34)

theorem d736 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 50 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b47 : ¬ v 47 := u4x2 (d721 v h) b46 (neg2 b50) b43
  have b21 : v 21 := u3x0 h.g2.c416 b47 (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b27 : v 27 := u3x0 h.g2.c444 b47 b30
  exact u4x4 h.g0.c231 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d737 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr z)
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b29 : v 29 := u3x0 (d670 v h) b35 b43
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b50 : v 50 := u3x0 (d735 v h) b35 b43
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b47 : ¬ v 47 := u4x2 (d721 v h) b46 (neg2 b50) b43
  have b21 : v 21 := u3x0 h.g2.c416 b47 (neg2 b50)
  have b30 : v 30 := u3x0 (d736 v h) (neg2 b50) b43
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  have b36 : ¬ v 36 := u4x1 h.g1.c305 (neg2 b31) (neg2 b37) (neg2 b42)
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b33 : v 33 := u3x0 h.g3.c480 b47 b36
  exact u4x4 h.g1.c246 (neg2 b20) (neg2 b21) (neg2 b32) (neg2 b33)

theorem d738 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 50 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b47 : ¬ v 47 := u4x2 (d721 v h) b46 (neg2 b50) b43
  have b39 : ¬ v 39 := u3x1 (d722 v h) (neg2 b50) b43
  have b48 : v 48 := u3x2 h.g3.c514 b39 b47
  have b14 : v 14 := u3x0 h.g2.c380 b43 (neg2 b48)
  have b30 : v 30 := u3x0 (d736 v h) (neg2 b50) b43
  have b20 : v 20 := u3x0 h.g2.c407 b43 (neg2 b50)
  have b35 : v 35 := u2x0 (d737 v h) b43
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b17 : ¬ v 17 := u5x1 (d555 v h) (neg2 b29) (neg2 b14) b43 (neg2 b35)
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b13 : v 13 := u3x0 h.g2.c377 b17 (neg2 b48)
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  exact u5x5 (d720 v h) (neg2 b37) (neg2 b13) b46 (neg2 b20) b43

theorem d739 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr z)
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b30 : v 30 := u3x0 (d736 v h) (neg2 b50) b43
  have b29 : ¬ v 29 := u3x0 (d738 v h) (neg2 b50) b43
  have b41 : ¬ v 41 := u4x0 (d649 v h) b43 b46 b29
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  exact u4x4 h.g1.c290 (neg2 b25) (neg2 b30) (neg2 b37) (neg2 b42)

theorem d740 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr z)
  have b50 : ¬ v 50 := u2x0 (d739 v h) b43
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b41 : ¬ v 41 := u4x0 (d649 v h) b43 b46 b29
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  exact u4x4 h.g1.c288 (neg2 b25) (neg2 b28) (neg2 b37) (neg2 b40)

theorem d741 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 41 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  have b50 : ¬ v 50 := u2x0 (d739 v h) b43
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b29 : v 29 := u2x0 (d740 v h) b43
  have b35 : v 35 := u2x0 (d737 v h) b43
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b31 : ¬ v 31 := u4x2 h.g1.c274 (neg2 b25) (neg2 b29) (neg2 b35)
  have b30 : ¬ v 30 := u4x1 h.g1.c290 (neg2 b25) (neg2 b37) (neg2 b42)
  have b44 : v 44 := u3x1 h.g2.c460 b31 b46
  have b2 : ¬ v 2 := u5x1 (d733 v h) b30 b50 (neg2 b29) b43
  have b7 : v 7 := u3x0 h.g1.c337 (neg2 b44) b50
  have b11 : v 11 := u3x2 h.g1.c318 b2 b43
  exact u4x4 h.g0.c89 (neg2 b7) (neg2 b11) (neg2 b40) (neg2 b42)

theorem d742 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr z)
  have b29 : v 29 := u2x0 (d740 v h) b43
  have b50 : ¬ v 50 := u2x0 (d739 v h) b43
  have b35 : v 35 := u2x0 (d737 v h) b43
  have b46 : ¬ v 46 := u2x0 (d732 v h) b43
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b25 : ¬ v 25 := u3x0 (d741 v h) b41 b43
  have b44 : v 44 := u3x1 h.g2.c424 b25 b46
  have b7 : v 7 := u3x0 h.g1.c337 (neg2 b44) b50
  have b11 : ¬ v 11 := u4x1 h.g0.c89 (neg2 b7) (neg2 b40) (neg2 b42)
  have b2 : v 2 := u3x0 h.g1.c321 (neg2 b44) b11
  have b5 : v 5 := u3x0 h.g1.c330 (neg2 b44) b11
  have b30 : v 30 := u5x0 (d733 v h) (neg2 b2) b50 (neg2 b29) b43
  have b39 : ¬ v 39 := u4x2 h.g0.c85 (neg2 b5) (neg2 b7) (neg2 b40)
  have b36 : ¬ v 36 := u4x3 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35)
  have b48 : v 48 := u3x2 h.g3.c520 b39 b41
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  have b47 : ¬ v 47 := u5x1 (d702 v h) (neg2 b48) (neg2 b7) (neg2 b2) b43
  have b33 : ¬ v 33 := u4x3 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32)
  exact u3x3 h.g3.c480 b33 b47 b36

theorem d743 (v : Nat → Prop) (h : Inputs v) : v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected z
  have b42 : v 42 := u2x0 (d704 v h) b43
  have b35 : v 35 := u2x0 (d737 v h) b43
  have b29 : v 29 := u2x0 (d740 v h) b43
  have b41 : v 41 := u2x0 (d742 v h) b43
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b26 : v 26 := u3x0 h.g2.c435 b43 b30
  have b32 : v 32 := u3x0 h.g3.c471 b43 b36
  exact u4x4 h.g1.c278 (neg2 b26) (neg2 b29) (neg2 b32) (neg2 b35)

theorem d744 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b39 : ¬ v 39 := u5x2 (d584 v h) (neg2 b29) (neg2 b35) b47 (neg2 b41)
  have b42 : v 42 := u3x2 h.g3.c516 b39 b47
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b27 : v 27 := u3x0 h.g2.c444 b47 b30
  have b33 : v 33 := u3x0 h.g3.c480 b47 b36
  exact u4x4 h.g1.c281 (neg2 b27) (neg2 b29) (neg2 b33) (neg2 b35)

theorem d745 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b3 : v 3 := u3x0 h.g2.c346 (neg2 b43) b46
  have b47 : ¬ v 47 := u4x2 (d589 v h) b50 b46 (neg2 b43)
  have b35 : v 35 := u5x0 (d628 v h) (neg2 b8) b50 (neg2 b3) b46
  exact u4x4 (d744 v h) b47 (neg2 b35) (neg2 b29) (neg2 b41)

theorem d746 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b47 : v 47 := u4x0 (d744 v h) (neg2 b35) (neg2 b29) (neg2 b41)
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b40 : ¬ v 40 := u4x2 h.g0.c224 (neg2 b16) (neg2 b18) (neg2 b42)
  have b49 : v 49 := u3x1 h.g3.c523 b40 b50
  have b44 : ¬ v 44 := u4x0 (d608 v h) (neg2 b49) (neg2 b43) (neg2 b47)
  have b31 : v 31 := u3x0 h.g2.c462 b44 b36
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  exact u4x4 h.g1.c274 (neg2 b25) (neg2 b29) (neg2 b31) (neg2 b35)

theorem d748 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 42 ∨ ¬ v 47 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b49 : ¬ v 49 := u4x1 (d608 v h) (neg2 b44) (neg2 b43) (neg2 b47)
  have b40 : ¬ v 40 := u6x5 (d613 v h) (neg2 b44) b49 (neg2 b47) (neg2 b41) (neg2 b43)
  exact u3x3 h.g3.c525 b40 b49 b42

theorem d749 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u4x0 (d744 v h) (neg2 b35) (neg2 b29) (neg2 b41)
  have b44 : ¬ v 44 := u4x0 (d748 v h) b42 (neg2 b47) (neg2 b41)
  have b37 : v 37 := u3x0 h.g3.c498 b44 b42
  exact u5x5 (d602 v h) (neg2 b35) (neg2 b29) (neg2 b37) b44 (neg2 b41)

theorem d750 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b47 : v 47 := u4x0 (d744 v h) (neg2 b35) (neg2 b29) (neg2 b41)
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b42 : v 42 := u4x0 (d749 v h) (neg2 b35) (neg2 b41) (neg2 b29)
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b18 : ¬ v 18 := u6x1 (d746 v h) (neg2 b42) (neg2 b35) (neg2 b41) (neg2 b29) b50
  have b13 : v 13 := u3x0 h.g2.c375 (neg2 b47) b18
  have b3 : ¬ v 3 := u4x0 h.g0.c93 (neg2 b8) (neg2 b13) (neg2 b16)
  have b12 : v 12 := u3x2 h.g2.c348 b3 (neg2 b43)
  have b40 : ¬ v 40 := u4x2 h.g0.c164 (neg2 b8) (neg2 b12) (neg2 b42)
  have b49 : v 49 := u3x1 h.g3.c523 b40 b50
  have b44 : ¬ v 44 := u4x0 (d608 v h) (neg2 b49) (neg2 b43) (neg2 b47)
  have b31 : v 31 := u3x0 h.g2.c462 b44 b36
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  exact u4x4 h.g1.c274 (neg2 b25) (neg2 b29) (neg2 b31) (neg2 b35)

theorem d751 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 16 ∨ ¬ v 47 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b14 : v 14 := u3x0 h.g2.c384 (neg2 b47) b18
  have b13 : v 13 := u3x0 h.g2.c375 (neg2 b47) b18
  have b32 : ¬ v 32 := u4x2 h.g0.c202 (neg2 b14) (neg2 b16) (neg2 b34)
  have b3 : ¬ v 3 := u4x0 h.g0.c93 (neg2 b8) (neg2 b13) (neg2 b16)
  have b45 : v 45 := u3x2 h.g3.c475 b32 b35
  exact u3x3 h.g2.c347 b3 (neg2 b43) (neg2 b45)

theorem d752 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 35 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b18 : v 18 := u6x0 (d751 v h) (neg2 b16) (neg2 b47) (neg2 b34) b35 (neg2 b8)
  have b12 : ¬ v 12 := u5x1 (d600 v h) b50 (neg2 b18) (neg2 b47) (neg2 b43)
  have b36 : ¬ v 36 := u4x3 h.g0.c209 (neg2 b16) (neg2 b18) (neg2 b34)
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b33 : v 33 := u3x0 h.g3.c486 b35 b36
  exact u4x4 h.g0.c145 (neg2 b6) (neg2 b8) (neg2 b33) (neg2 b34)

theorem d755 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 35 ∨ ¬ v 46 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b47 : ¬ v 47 := u3x0 (d752 v h) b35 b50
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b2 : v 2 := u3x0 h.g1.c323 b9 (neg2 b46)
  have b7 : v 7 := u3x0 h.g2.c341 b9 (neg2 b46)
  have b45 : v 45 := u5x1 (d616 v h) b35 b50 (neg2 b7) (neg2 b2)
  have b6 : ¬ v 6 := u4x2 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b8)
  exact u3x3 h.g2.c356 b6 (neg2 b43) (neg2 b45)

theorem d756 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 29 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b46 : v 46 := u4x0 (d745 v h) (neg2 b41) (neg2 b29) b50
  have b35 : ¬ v 35 := u4x0 (d750 v h) (neg2 b41) (neg2 b29) b50
  have b47 : ¬ v 47 := u3x0 (d752 v h) b35 b50
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b9 : v 9 := u4x0 (d755 v h) b35 (neg2 b46) b50
  have b39 : ¬ v 39 := u4x2 h.g0.c86 (neg2 b5) (neg2 b9) (neg2 b41)
  have b27 : ¬ v 27 := u4x2 h.g0.c56 (neg2 b5) (neg2 b9) (neg2 b29)
  have b42 : v 42 := u3x2 h.g3.c516 b39 b47
  have b30 : v 30 := u3x2 h.g2.c444 b27 b47
  exact u4x4 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b41) (neg2 b42)

theorem d757 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 47 ∨ ¬ v 34 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b12 : ¬ v 12 := u4x1 h.g0.c164 (neg2 b8) (neg2 b40) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g1.c314 (neg2 b34) (neg2 b40) (neg2 b42)
  have b6 : v 6 := u3x0 h.g2.c354 b47 b12
  have b33 : v 33 := u3x0 h.g3.c486 b35 b36
  exact u4x4 h.g0.c145 (neg2 b6) (neg2 b8) (neg2 b33) (neg2 b34)

theorem d758 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b38 : v 38 := u3x0 h.g3.c513 b41 b42
  exact u3x3 (d700 v h) b41 (neg2 b38) b42

theorem d759 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 29 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b41 : ¬ v 41 := u3x0 (d756 v h) (neg2 b29) b50
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b12 : ¬ v 12 := u4x1 h.g0.c164 (neg2 b8) (neg2 b40) (neg2 b42)
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b39 : ¬ v 39 := u4x2 h.g0.c160 (neg2 b6) (neg2 b8) (neg2 b40)
  have b48 : v 48 := u3x2 h.g3.c520 b39 b41
  have b3 : v 3 := u3x0 h.g2.c348 (neg2 b43) b12
  have b13 : v 13 := u3x0 h.g2.c371 b44 (neg2 b48)
  have b16 : ¬ v 16 := u4x3 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13)
  have b47 : ¬ v 47 := u3x1 h.g2.c392 b16 (neg2 b48)
  have b17 : v 17 := u3x1 h.g2.c394 b16 b50
  have b35 : ¬ v 35 := u5x1 (d559 v h) (neg2 b29) (neg2 b17) (neg2 b13) b44
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  exact u6x6 (d757 v h) (neg2 b42) b47 (neg2 b34) b35 (neg2 b40) (neg2 b8)

theorem d760 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr z)
  have b43 : v 43 := u1x0 (d743 v h) 
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b41 : ¬ v 41 := u3x0 (d756 v h) (neg2 b29) b50
  have b40 : v 40 := u3x0 h.g3.c529 b41 b50
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b12 : ¬ v 12 := u4x1 h.g0.c164 (neg2 b8) (neg2 b40) (neg2 b42)
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b3 : v 3 := u3x0 h.g2.c348 (neg2 b43) b12
  have b37 : ¬ v 37 := u4x2 h.g0.c153 (neg2 b3) (neg2 b8) (neg2 b40)
  have b46 : v 46 := u3x2 h.g3.c502 b37 b41
  have b44 : v 44 := u3x0 (d759 v h) (neg2 b29) b50
  have b7 : v 7 := u3x0 h.g1.c337 (neg2 b44) b50
  have b5 : v 5 := u3x0 h.g1.c329 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d761 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 42 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b30 : ¬ v 30 := u4x1 h.g1.c299 (neg2 b28) (neg2 b40) (neg2 b42)
  have b12 : ¬ v 12 := u4x1 h.g0.c164 (neg2 b8) (neg2 b40) (neg2 b42)
  have b25 : v 25 := u3x0 h.g2.c432 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b3 : v 3 := u3x0 h.g2.c348 (neg2 b43) b12
  exact u4x4 h.g0.c122 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d762 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 25 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b30 : v 30 := u3x2 h.g2.c432 b25 b29
  have b12 : ¬ v 12 := u4x1 h.g0.c134 (neg2 b8) (neg2 b28) (neg2 b30)
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b46 : v 46 := u3x2 h.g2.c430 b25 b29
  have b7 : v 7 := u3x0 h.g1.c337 (neg2 b44) b50
  have b5 : v 5 := u3x0 h.g1.c329 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d763 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 3 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b25 : ¬ v 25 := u4x2 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b28)
  have b30 : v 30 := u3x2 h.g2.c432 b25 b29
  have b12 : ¬ v 12 := u4x1 h.g0.c134 (neg2 b8) (neg2 b28) (neg2 b30)
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b48 : v 48 := u5x4 (d626 v h) b29 b50 (neg2 b8) (neg2 b6)
  have b44 : ¬ v 44 := u3x0 (d762 v h) b25 b50
  have b13 : v 13 := u3x0 h.g2.c371 b44 (neg2 b48)
  have b16 : ¬ v 16 := u4x3 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13)
  have b47 : ¬ v 47 := u3x1 h.g2.c392 b16 (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g0.c145 (neg2 b6) (neg2 b8) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c284 (neg2 b28) (neg2 b30) (neg2 b34)
  exact u3x3 h.g3.c480 b33 b47 b36

theorem d764 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 42 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b40 : ¬ v 40 := u3x0 (d761 v h) (neg2 b42) b50
  have b41 : v 41 := u3x1 h.g3.c529 b40 b50
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b25 : ¬ v 25 := u4x2 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b28)
  have b46 : v 46 := u3x2 h.g2.c430 b25 b29
  have b30 : v 30 := u3x2 h.g2.c432 b25 b29
  have b12 : ¬ v 12 := u4x1 h.g0.c134 (neg2 b8) (neg2 b28) (neg2 b30)
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b48 : v 48 := u5x4 (d626 v h) b29 b50 (neg2 b8) (neg2 b6)
  have b44 : ¬ v 44 := u3x0 (d762 v h) b25 b50
  have b13 : v 13 := u3x0 h.g2.c371 b44 (neg2 b48)
  have b16 : ¬ v 16 := u4x3 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13)
  have b47 : ¬ v 47 := u3x1 h.g2.c392 b16 (neg2 b48)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b7 : ¬ v 7 := u4x1 h.g0.c10 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : v 9 := u3x1 h.g2.c340 b7 b50
  have b34 : ¬ v 34 := u3x0 (d763 v h) (neg2 b3) b50
  have b35 : v 35 := u3x1 h.g3.c493 b34 b50
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b35)
  exact u3x3 h.g3.c480 b33 b47 b36

theorem d765 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 36 ∨ ¬ v 35 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b33 : v 33 := u3x0 h.g3.c480 b47 b36
  have b2 : ¬ v 2 := u4x0 h.g0.c51 (neg2 b5) (neg2 b26) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b33) (neg2 b35)
  exact u3x3 h.g1.c323 b2 b9 (neg2 b46)

theorem d766 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 42 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b40 : ¬ v 40 := u3x0 (d761 v h) (neg2 b42) b50
  have b49 : v 49 := u3x1 h.g3.c523 b40 b50
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b3 : ¬ v 3 := u3x0 (d764 v h) (neg2 b42) b50
  have b45 : ¬ v 45 := u3x2 h.g2.c347 b3 (neg2 b43)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b20 : v 20 := u3x0 h.g2.c409 (neg2 b49) b45
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b12 : v 12 := u3x2 h.g2.c348 b3 (neg2 b43)
  have b30 : ¬ v 30 := u4x3 h.g0.c134 (neg2 b8) (neg2 b12) (neg2 b28)
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b21 : ¬ v 21 := u4x1 h.g0.c231 (neg2 b20) (neg2 b26) (neg2 b27)
  have b48 : v 48 := u3x2 h.g2.c418 b21 (neg2 b49)
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b14 : v 14 := u3x0 h.g2.c383 (neg2 b47) (neg2 b48)
  exact u5x5 (d618 v h) b29 b45 b50 (neg2 b14) (neg2 b16)

theorem d767 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 47 ∨ ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 41 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  exact u6x6 (d765 v h) b47 b36 (neg2 b35) (neg2 b27) (neg2 b26) (neg2 b46)

theorem d768 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr z)
  have b43 : v 43 := u1x0 (d743 v h) 
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b40 : ¬ v 40 := u3x0 (d761 v h) (neg2 b42) b50
  have b41 : v 41 := u3x1 h.g3.c529 b40 b50
  have b3 : ¬ v 3 := u3x0 (d764 v h) (neg2 b42) b50
  have b46 : v 46 := u3x2 h.g2.c346 b3 (neg2 b43)
  have b45 : ¬ v 45 := u3x2 h.g2.c347 b3 (neg2 b43)
  have b12 : v 12 := u3x2 h.g2.c348 b3 (neg2 b43)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b30 : ¬ v 30 := u4x3 h.g0.c134 (neg2 b8) (neg2 b12) (neg2 b28)
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b47 : ¬ v 47 := u3x0 (d766 v h) (neg2 b42) b50
  have b35 : ¬ v 35 := u7x0 (d767 v h) b47 (neg2 b27) (neg2 b26) (neg2 b46) (neg2 b41) (neg2 b42)
  have b34 : v 34 := u3x0 h.g3.c493 b35 b50
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  exact u4x4 h.g1.c277 (neg2 b26) (neg2 b28) (neg2 b32) (neg2 b34)

theorem d770 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 47 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b42 : ¬ v 42 := u2x0 (d768 v h) b50
  have b39 : v 39 := u3x0 h.g3.c516 b47 b42
  have b41 : v 41 := u2x1 (d758 v h) b42
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b9 : ¬ v 9 := u4x1 h.g0.c86 (neg2 b5) (neg2 b39) (neg2 b41)
  have b2 : v 2 := u3x0 h.g1.c323 b9 (neg2 b46)
  have b7 : v 7 := u3x0 h.g2.c341 b9 (neg2 b46)
  have b6 : ¬ v 6 := u4x2 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b8)
  have b26 : ¬ v 26 := u4x2 h.g0.c52 (neg2 b2) (neg2 b7) (neg2 b28)
  have b45 : ¬ v 45 := u3x2 h.g2.c356 b6 (neg2 b43)
  exact u3x3 h.g2.c439 b26 b29 b45

theorem d771 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr z)
  have b43 : v 43 := u1x0 (d743 v h) 
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b3 : v 3 := u3x0 h.g2.c346 (neg2 b43) b46
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  exact u4x4 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b25) (neg2 b28)

theorem d772 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr z)
  have b43 : v 43 := u1x0 (d743 v h) 
  have b46 : v 46 := u2x0 (d771 v h) b50
  have b47 : v 47 := u3x1 (d770 v h) (neg2 b46) b50
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b28 : v 28 := u3x0 h.g2.c457 b29 b50
  have b8 : v 8 := u3x0 h.g2.c364 (neg2 b43) b50
  have b25 : ¬ v 25 := u4x2 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b28)
  have b13 : ¬ v 13 := u4x2 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b16)
  have b30 : v 30 := u3x2 h.g2.c432 b25 b29
  have b18 : v 18 := u3x2 h.g2.c375 b13 (neg2 b47)
  exact u4x4 h.g0.c194 (neg2 b16) (neg2 b18) (neg2 b28) (neg2 b30)

theorem d773 (v : Nat → Prop) (h : Inputs v) : v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected z
  have b43 : v 43 := u1x0 (d743 v h) 
  have b29 : ¬ v 29 := u2x0 (d760 v h) b50
  have b46 : v 46 := u2x0 (d771 v h) b50
  have b47 : v 47 := u3x1 (d770 v h) (neg2 b46) b50
  have b16 : v 16 := u3x0 h.g2.c391 (neg2 b47) b50
  have b3 : ¬ v 3 := u2x0 (d772 v h) b50
  have b45 : ¬ v 45 := u3x2 h.g2.c347 b3 (neg2 b43)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  exact u5x5 (d618 v h) b29 b45 b50 (neg2 b14) (neg2 b16)

theorem d774 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 28 ∨ ¬ v 8 ∨ v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b45 : ¬ v 45 := u3x2 h.g2.c347 b3 (neg2 b43)
  have b12 : v 12 := u3x2 h.g2.c348 b3 (neg2 b43)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b30 : ¬ v 30 := u4x3 h.g0.c134 (neg2 b8) (neg2 b12) (neg2 b28)
  have b16 : ¬ v 16 := u4x1 h.g0.c187 (neg2 b14) (neg2 b26) (neg2 b28)
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b48 : ¬ v 48 := u3x2 h.g2.c392 b16 (neg2 b47)
  have b6 : ¬ v 6 := u4x0 h.g0.c130 (neg2 b8) (neg2 b27) (neg2 b28)
  exact u3x3 h.g2.c355 b6 (neg2 b43) b48

theorem d775 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 8 ∨ ¬ v 47 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b3 : v 3 := u5x0 (d774 v h) (neg2 b28) (neg2 b8) b29 (neg2 b47)
  have b25 : ¬ v 25 := u4x2 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b28)
  have b30 : v 30 := u3x2 h.g2.c432 b25 b29
  have b12 : ¬ v 12 := u4x1 h.g0.c134 (neg2 b8) (neg2 b28) (neg2 b30)
  have b6 : v 6 := u3x0 h.g2.c357 (neg2 b43) b12
  have b27 : ¬ v 27 := u4x2 h.g0.c130 (neg2 b6) (neg2 b8) (neg2 b28)
  have b48 : v 48 := u3x2 h.g2.c448 b27 b29
  have b13 : v 13 := u3x0 h.g2.c374 (neg2 b47) (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c392 (neg2 b47) (neg2 b48)
  exact u4x4 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13) (neg2 b16)

theorem d776 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 18 ∨ ¬ v 30 ∨ v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  exact u4x4 h.g0.c189 (neg2 b14) (neg2 b18) (neg2 b26) (neg2 b30)

theorem d777 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 23 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b37 : ¬ v 37 := u4x2 h.g1.c259 (neg2 b19) (neg2 b23) (neg2 b41)
  have b42 : v 42 := u3x2 h.g3.c498 b37 b44
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b31 : ¬ v 31 := u4x2 h.g1.c244 (neg2 b19) (neg2 b23) (neg2 b35)
  exact u3x3 h.g2.c462 b31 b44 b36

theorem d779 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 27 ∨ v 48 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b39 : v 39 := u3x0 h.g3.c520 b41 b48
  exact u4x4 h.g1.c297 (neg2 b27) (neg2 b30) (neg2 b39) (neg2 b42)

theorem d780 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 3 ∨ ¬ v 30 ∨ v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b46 : v 46 := u3x2 h.g2.c373 b13 (neg2 b47)
  have b48 : ¬ v 48 := u3x2 h.g2.c374 b13 (neg2 b47)
  have b6 : v 6 := u3x0 h.g2.c355 (neg2 b43) b48
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b44 : ¬ v 44 := u5x2 (d624 v h) (neg2 b46) b29 b48 (neg2 b43)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b21 : ¬ v 21 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19)
  have b23 : v 23 := u3x1 h.g2.c422 b21 (neg2 b50)
  have b41 : v 41 := u4x0 (d779 v h) (neg2 b27) b48 (neg2 b30)
  have b35 : ¬ v 35 := u4x0 (d777 v h) (neg2 b41) (neg2 b23) b44
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b36 : ¬ v 36 := u5x2 (d657 v h) b48 (neg2 b30) b29 b35
  have b31 : ¬ v 31 := u4x2 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u3x3 h.g3.c468 b31 b35 b36

theorem d781 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b28 : ¬ v 28 := u4x0 (d775 v h) (neg2 b8) (neg2 b47) b29
  have b30 : v 30 := u3x2 h.g2.c459 b28 b29
  have b13 : v 13 := u5x0 (d780 v h) (neg2 b3) (neg2 b30) b29 (neg2 b47)
  have b16 : ¬ v 16 := u4x3 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13)
  have b48 : ¬ v 48 := u3x2 h.g2.c392 b16 (neg2 b47)
  have b6 : v 6 := u3x0 h.g2.c355 (neg2 b43) b48
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  have b46 : v 46 := u5x4 (d570 v h) b29 b48 (neg2 b6) (neg2 b3)
  have b41 : v 41 := u4x0 (d779 v h) (neg2 b27) b48 (neg2 b30)
  have b44 : ¬ v 44 := u5x2 (d624 v h) (neg2 b46) b29 b48 (neg2 b43)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b21 : ¬ v 21 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19)
  have b23 : v 23 := u3x1 h.g2.c422 b21 (neg2 b50)
  have b35 : ¬ v 35 := u4x0 (d777 v h) (neg2 b41) (neg2 b23) b44
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b36 : ¬ v 36 := u5x2 (d657 v h) b48 (neg2 b30) b29 b35
  have b31 : ¬ v 31 := u4x2 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u3x3 h.g3.c468 b31 b35 b36

theorem d782 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 12 ∨ ¬ v 30 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b6 : v 6 := u3x0 h.g2.c355 (neg2 b43) b48
  have b27 : v 27 := u3x0 h.g2.c448 b29 b48
  exact u4x4 h.g0.c132 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d784 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 26 ∨ v 45 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  exact u4x4 h.g1.c294 (neg2 b26) (neg2 b30) (neg2 b38) (neg2 b42)

theorem d785 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b43 : v 43 := u1x0 (d743 v h) 
  have b28 : ¬ v 28 := u4x0 (d775 v h) (neg2 b8) (neg2 b47) b29
  have b30 : v 30 := u3x2 h.g2.c459 b28 b29
  have b3 : ¬ v 3 := u4x0 (d781 v h) (neg2 b8) b29 (neg2 b47)
  have b46 : v 46 := u3x2 h.g2.c346 b3 (neg2 b43)
  have b45 : ¬ v 45 := u3x2 h.g2.c347 b3 (neg2 b43)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b18 : ¬ v 18 := u5x1 (d776 v h) b45 (neg2 b30) b29 (neg2 b47)
  have b13 : v 13 := u3x0 h.g2.c375 (neg2 b47) b18
  have b16 : v 16 := u3x0 h.g2.c393 (neg2 b47) b18
  have b49 : ¬ v 49 := u4x0 (d595 v h) (neg2 b14) (neg2 b50) (neg2 b13)
  have b7 : v 7 := u3x0 h.g1.c335 b49 (neg2 b46)
  have b2 : ¬ v 2 := u4x0 h.g0.c22 (neg2 b7) (neg2 b14) (neg2 b16)
  have b44 : ¬ v 44 := u3x1 h.g1.c320 b2 (neg2 b46)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b20 : ¬ v 20 := u4x3 h.g0.c166 (neg2 b13) (neg2 b14) (neg2 b19)
  have b23 : v 23 := u3x1 h.g2.c413 b20 (neg2 b50)
  have b41 : v 41 := u4x0 (d784 v h) (neg2 b26) b45 (neg2 b30)
  have b35 : ¬ v 35 := u4x0 (d777 v h) (neg2 b41) (neg2 b23) b44
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b36 : ¬ v 36 := u5x2 (d662 v h) b45 (neg2 b30) b29 b35
  have b31 : ¬ v 31 := u4x2 h.g0.c196 (neg2 b13) (neg2 b14) (neg2 b32)
  exact u3x3 h.g3.c468 b31 b35 b36

theorem d786 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b8 : ¬ v 8 := u3x0 (d785 v h) b29 (neg2 b47)
  have b45 : ¬ v 45 := u3x2 h.g2.c365 b8 (neg2 b43)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b12 : v 12 := u3x2 h.g2.c366 b8 (neg2 b43)
  have b18 : ¬ v 18 := u5x1 (d776 v h) b45 (neg2 b30) b29 (neg2 b47)
  have b48 : v 48 := u4x0 (d782 v h) (neg2 b12) (neg2 b30) b29
  have b41 : v 41 := u4x0 (d784 v h) (neg2 b26) b45 (neg2 b30)
  have b13 : v 13 := u3x0 h.g2.c375 (neg2 b47) b18
  have b16 : v 16 := u3x0 h.g2.c393 (neg2 b47) b18
  have b25 : ¬ v 25 := u4x2 h.g0.c181 (neg2 b13) (neg2 b14) (neg2 b26)
  have b46 : v 46 := u3x2 h.g2.c430 b25 b29
  have b7 : v 7 := u5x0 (d667 v h) (neg2 b50) (neg2 b14) (neg2 b48) (neg2 b46)
  have b2 : ¬ v 2 := u4x0 h.g0.c22 (neg2 b7) (neg2 b14) (neg2 b16)
  have b44 : ¬ v 44 := u3x1 h.g1.c320 b2 (neg2 b46)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b20 : ¬ v 20 := u4x3 h.g0.c166 (neg2 b13) (neg2 b14) (neg2 b19)
  have b23 : v 23 := u3x1 h.g2.c413 b20 (neg2 b50)
  have b35 : ¬ v 35 := u4x0 (d777 v h) (neg2 b41) (neg2 b23) b44
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b36 : ¬ v 36 := u5x2 (d662 v h) b45 (neg2 b30) b29 b35
  have b31 : ¬ v 31 := u4x2 h.g0.c196 (neg2 b13) (neg2 b14) (neg2 b32)
  exact u3x3 h.g3.c468 b31 b35 b36

theorem d787 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 48 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  exact u4x4 h.g1.c276 (neg2 b26) (neg2 b27) (neg2 b32) (neg2 b33)

theorem d788 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b43 : v 43 := u1x0 (d743 v h) 
  have b8 : ¬ v 8 := u3x0 (d785 v h) b29 (neg2 b47)
  have b45 : ¬ v 45 := u3x2 h.g2.c365 b8 (neg2 b43)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b30 : ¬ v 30 := u3x0 (d786 v h) b29 (neg2 b47)
  have b25 : v 25 := u3x0 h.g2.c432 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b13 : ¬ v 13 := u4x0 h.g0.c181 (neg2 b14) (neg2 b25) (neg2 b26)
  have b46 : v 46 := u3x2 h.g2.c373 b13 (neg2 b47)
  have b48 : ¬ v 48 := u3x2 h.g2.c374 b13 (neg2 b47)
  have b18 : v 18 := u3x2 h.g2.c375 b13 (neg2 b47)
  have b44 : ¬ v 44 := u5x2 (d624 v h) (neg2 b46) b29 b48 (neg2 b43)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b21 : ¬ v 21 := u4x1 h.g0.c227 (neg2 b19) (neg2 b25) (neg2 b27)
  have b23 : v 23 := u3x1 h.g2.c422 b21 (neg2 b50)
  have b35 : v 35 := u5x0 (d787 v h) b48 (neg2 b27) (neg2 b26) b45
  have b41 : ¬ v 41 := u4x1 (d777 v h) (neg2 b35) (neg2 b23) b44
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  exact u4x4 h.g0.c219 (neg2 b14) (neg2 b18) (neg2 b38) (neg2 b42)

theorem d789 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 20 ∨ ¬ v 19 ∨ v 41 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  have b13 : ¬ v 13 := u4x0 h.g0.c166 (neg2 b14) (neg2 b19) (neg2 b20)
  have b18 : ¬ v 18 := u4x1 h.g0.c219 (neg2 b14) (neg2 b38) (neg2 b42)
  exact u3x3 h.g2.c375 b13 (neg2 b47) b18

theorem d790 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 41 ∨ v 30 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b43 : v 43 := u1x0 (d743 v h) 
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  have b23 : ¬ v 23 := u4x1 h.g0.c229 (neg2 b19) (neg2 b25) (neg2 b29)
  have b21 : v 21 := u3x0 h.g2.c422 b23 (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b45 : v 45 := u5x0 (d789 v h) (neg2 b20) (neg2 b19) b41 (neg2 b47)
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  exact u4x4 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19) (neg2 b21)

theorem d792 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 45 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b8 : v 8 := u3x0 h.g2.c365 (neg2 b43) (neg2 b45)
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b7 : v 7 := u3x0 h.g1.c338 (neg2 b44) (neg2 b46)
  have b5 : v 5 := u3x0 h.g1.c329 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c10 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d793 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 44 ∨ v 41 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b8 : v 8 := u3x0 h.g2.c365 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b46 : ¬ v 46 := u3x0 (d792 v h) (neg2 b45) (neg2 b44)
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b18 : ¬ v 18 := u4x1 h.g0.c215 (neg2 b13) (neg2 b37) (neg2 b42)
  have b16 : ¬ v 16 := u4x3 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13)
  exact u3x3 h.g2.c393 b16 (neg2 b47) b18

theorem d794 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 30 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b44 : v 44 := u4x0 (d790 v h) b41 b30 (neg2 b47)
  have b49 : ¬ v 49 := u4x1 (d608 v h) (neg2 b44) (neg2 b43) (neg2 b47)
  have b45 : ¬ v 45 := u4x0 (d793 v h) (neg2 b44) b41 (neg2 b47)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  have b2 : v 2 := u3x0 h.g1.c319 (neg2 b44) b45
  have b18 : ¬ v 18 := u4x1 h.g0.c219 (neg2 b14) (neg2 b38) (neg2 b42)
  have b11 : ¬ v 11 := u4x1 h.g0.c84 (neg2 b2) (neg2 b38) (neg2 b42)
  have b16 : v 16 := u3x0 h.g2.c393 (neg2 b47) b18
  have b7 : v 7 := u3x0 h.g1.c336 b49 b11
  exact u4x4 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14) (neg2 b16)

theorem d795 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 28 ∨ v 49 ∨ ¬ v 42 ∨ ¬ v 41 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b34 : ¬ v 34 := u4x2 h.g1.c283 (neg2 b28) (neg2 b29) (neg2 b35)
  exact u3x3 h.g3.c489 b34 b49 b36

theorem d796 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 35 ∨ ¬ v 44 ∨ v 45 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b2 : v 2 := u3x0 h.g1.c319 (neg2 b44) b45
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b46 : v 46 := u5x4 (d593 v h) b35 (neg2 b14) b45 (neg2 b13)
  have b31 : ¬ v 31 := u4x2 h.g0.c196 (neg2 b13) (neg2 b14) (neg2 b32)
  have b7 : v 7 := u3x0 h.g1.c338 (neg2 b44) (neg2 b46)
  have b36 : v 36 := u3x2 h.g3.c468 b31 b35
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b2) (neg2 b7) (neg2 b14)
  have b18 : ¬ v 18 := u4x1 h.g0.c204 (neg2 b14) (neg2 b32) (neg2 b36)
  exact u3x3 h.g2.c393 b16 (neg2 b47) b18

theorem d797 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 45 ∨ v 30 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b41 : v 41 := u3x0 (d794 v h) b30 (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b42 : v 42 := u4x1 (d748 v h) (neg2 b44) (neg2 b47) (neg2 b41)
  have b49 : ¬ v 49 := u4x1 (d608 v h) (neg2 b44) (neg2 b43) (neg2 b47)
  have b2 : v 2 := u3x0 h.g1.c319 (neg2 b44) b45
  have b28 : v 28 := u3x0 h.g2.c453 b49 b30
  have b35 : ¬ v 35 := u6x0 (d795 v h) (neg2 b28) b49 (neg2 b42) (neg2 b41) (neg2 b29)
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b13 : ¬ v 13 := u5x0 (d796 v h) b35 (neg2 b44) b45 (neg2 b47)
  have b46 : v 46 := u3x2 h.g2.c373 b13 (neg2 b47)
  have b48 : ¬ v 48 := u3x2 h.g2.c374 b13 (neg2 b47)
  have b5 : v 5 := u3x0 h.g1.c329 (neg2 b44) (neg2 b46)
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32) (neg2 b33)

theorem d798 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 48 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  exact u4x4 h.g1.c246 (neg2 b20) (neg2 b21) (neg2 b32) (neg2 b33)

theorem d799 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 30 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b41 : v 41 := u3x0 (d794 v h) b30 (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b44 : ¬ v 44 := u4x0 (d797 v h) b45 b30 (neg2 b47)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  have b37 : ¬ v 37 := u4x2 h.g1.c289 (neg2 b25) (neg2 b29) (neg2 b41)
  have b23 : ¬ v 23 := u4x1 h.g0.c229 (neg2 b19) (neg2 b25) (neg2 b29)
  have b42 : v 42 := u3x2 h.g3.c498 b37 b44
  have b21 : v 21 := u3x0 h.g2.c422 b23 (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b13 : ¬ v 13 := u4x0 h.g0.c166 (neg2 b14) (neg2 b19) (neg2 b20)
  have b48 : ¬ v 48 := u3x2 h.g2.c374 b13 (neg2 b47)
  have b35 : v 35 := u5x0 (d798 v h) b48 (neg2 b20) (neg2 b21) b45
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b31 : ¬ v 31 := u4x2 h.g1.c274 (neg2 b25) (neg2 b29) (neg2 b35)
  exact u3x3 h.g2.c462 b31 b44 b36

theorem d800 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 30 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b25 : v 25 := u3x0 h.g2.c426 b44 b30
  have b21 : ¬ v 21 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g0.c229 (neg2 b19) (neg2 b25) (neg2 b29)
  exact u3x3 h.g2.c422 b21 b23 (neg2 b50)

theorem d801 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 48 ∨ v 46 ∨ ¬ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b33 : ¬ v 33 := u4x3 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b31)
  exact u3x3 h.g3.c484 b33 b35 b48

theorem d802 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b41 : v 41 := u3x0 (d794 v h) b30 (neg2 b47)
  have b45 : v 45 := u3x0 (d799 v h) b30 (neg2 b47)
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b8 : v 8 := u3x0 h.g2.c365 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b44 : v 44 := u5x0 (d800 v h) (neg2 b3) (neg2 b6) b30 (neg2 b29)
  have b49 : ¬ v 49 := u4x1 (d608 v h) (neg2 b44) (neg2 b43) (neg2 b47)
  have b46 : ¬ v 46 := u3x0 (d792 v h) (neg2 b45) (neg2 b44)
  have b28 : v 28 := u3x0 h.g2.c453 b49 b30
  have b13 : v 13 := u3x0 h.g2.c373 (neg2 b47) b46
  have b16 : ¬ v 16 := u4x3 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13)
  have b48 : ¬ v 48 := u3x2 h.g2.c392 b16 (neg2 b47)
  have b35 : v 35 := u5x0 (d801 v h) b48 b46 (neg2 b3) (neg2 b6)
  have b42 : v 42 := u4x1 (d748 v h) (neg2 b44) (neg2 b47) (neg2 b41)
  exact u6x6 (d795 v h) (neg2 b35) (neg2 b28) b49 (neg2 b42) (neg2 b41) (neg2 b29)

theorem d803 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b30 : v 30 := u2x0 (d802 v h) (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b41 : v 41 := u4x2 (d793 v h) (neg2 b45) (neg2 b44) (neg2 b47)
  have b42 : ¬ v 42 := u4x3 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b41)
  exact u4x4 (d748 v h) (neg2 b44) b42 (neg2 b47) (neg2 b41)

theorem d804 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b44 : ¬ v 44 := u3x0 (d803 v h) (neg2 b45) (neg2 b47)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b21 : ¬ v 21 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19)
  have b23 : v 23 := u3x1 h.g2.c422 b21 (neg2 b50)
  have b30 : v 30 := u2x0 (d802 v h) (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b42 : ¬ v 42 := u4x3 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b41)
  have b37 : ¬ v 37 := u4x2 h.g1.c259 (neg2 b19) (neg2 b23) (neg2 b41)
  exact u3x3 h.g3.c498 b37 b44 b42

theorem d805 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 35 ∨ ¬ v 45 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b41 : ¬ v 41 := u3x0 (d804 v h) (neg2 b45) (neg2 b47)
  have b42 : v 42 := u2x0 (d758 v h) b41
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b30 : v 30 := u2x0 (d802 v h) (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b33 : v 33 := u3x0 h.g3.c484 b35 b48
  have b36 : ¬ v 36 := u6x1 (d671 v h) (neg2 b42) (neg2 b30) (neg2 b33) b48 (neg2 b29)
  have b31 : ¬ v 31 := u4x2 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u3x3 h.g3.c468 b31 b35 b36

theorem d806 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 45 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b8 : v 8 := u3x0 h.g2.c365 (neg2 b43) (neg2 b45)
  have b13 : v 13 := u3x0 h.g2.c374 (neg2 b47) (neg2 b48)
  have b16 : v 16 := u3x0 h.g2.c392 (neg2 b47) (neg2 b48)
  exact u4x4 h.g0.c93 (neg2 b3) (neg2 b8) (neg2 b13) (neg2 b16)

theorem d807 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b30 : v 30 := u2x0 (d802 v h) (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b44 : ¬ v 44 := u3x0 (d803 v h) (neg2 b45) (neg2 b47)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b21 : ¬ v 21 := u4x3 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19)
  have b23 : v 23 := u3x1 h.g2.c422 b21 (neg2 b50)
  have b48 : ¬ v 48 := u3x0 (d806 v h) (neg2 b45) (neg2 b47)
  have b35 : v 35 := u4x1 (d805 v h) b48 (neg2 b45) (neg2 b47)
  have b36 : ¬ v 36 := u4x3 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35)
  have b31 : ¬ v 31 := u4x2 h.g1.c244 (neg2 b19) (neg2 b23) (neg2 b35)
  exact u3x3 h.g2.c462 b31 b44 b36

theorem d809 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 18 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b45 : ¬ v 45 := u2x0 (d807 v h) (neg2 b47)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b30 : v 30 := u2x0 (d802 v h) (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b38 : ¬ v 38 := u4x2 h.g0.c219 (neg2 b14) (neg2 b18) (neg2 b42)
  exact u3x3 h.g3.c511 b38 b41 b45

theorem d810 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 35 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u2x1 (d758 v h) b42
  exact u4x4 (d749 v h) b42 (neg2 b35) (neg2 b41) (neg2 b29)

theorem d811 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b45 : ¬ v 45 := u2x0 (d807 v h) (neg2 b47)
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b30 : v 30 := u2x0 (d802 v h) (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b36 : ¬ v 36 := u4x3 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35)
  have b42 : v 42 := u3x0 (d810 v h) (neg2 b35) (neg2 b29)
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b18 : ¬ v 18 := u3x1 (d809 v h) (neg2 b42) (neg2 b47)
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  have b13 : v 13 := u3x0 h.g2.c375 (neg2 b47) b18
  have b16 : v 16 := u3x0 h.g2.c393 (neg2 b47) b18
  have b37 : ¬ v 37 := u4x2 h.g0.c211 (neg2 b13) (neg2 b14) (neg2 b38)
  have b49 : ¬ v 49 := u4x0 (d595 v h) (neg2 b14) (neg2 b50) (neg2 b13)
  have b46 : v 46 := u3x2 h.g3.c502 b37 b41
  have b34 : v 34 := u3x0 h.g3.c489 b49 b36
  have b7 : v 7 := u3x0 h.g1.c335 b49 (neg2 b46)
  have b31 : ¬ v 31 := u4x2 h.g0.c198 (neg2 b13) (neg2 b16) (neg2 b34)
  have b2 : ¬ v 2 := u4x0 h.g0.c22 (neg2 b7) (neg2 b14) (neg2 b16)
  have b44 : v 44 := u3x1 h.g2.c462 b31 b36
  exact u3x3 h.g1.c320 b2 (neg2 b44) (neg2 b46)

theorem d812 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b45 : ¬ v 45 := u2x0 (d807 v h) (neg2 b47)
  have b35 : ¬ v 35 := u2x0 (d811 v h) (neg2 b47)
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b30 : v 30 := u2x0 (d802 v h) (neg2 b47)
  have b29 : v 29 := u2x0 (d788 v h) (neg2 b47)
  have b41 : ¬ v 41 := u4x2 h.g1.c300 (neg2 b29) (neg2 b30) (neg2 b42)
  have b18 : ¬ v 18 := u3x1 (d809 v h) (neg2 b42) (neg2 b47)
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  have b13 : v 13 := u3x0 h.g2.c375 (neg2 b47) b18
  have b36 : ¬ v 36 := u4x1 h.g1.c309 (neg2 b32) (neg2 b38) (neg2 b42)
  have b31 : ¬ v 31 := u4x2 h.g0.c196 (neg2 b13) (neg2 b14) (neg2 b32)
  exact u3x3 h.g3.c468 b31 b35 b36

theorem d813 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b14 : v 14 := u3x0 h.g2.c382 (neg2 b47) b45
  have b35 : ¬ v 35 := u2x0 (d811 v h) (neg2 b47)
  have b42 : ¬ v 42 := u2x0 (d812 v h) (neg2 b47)
  have b41 : v 41 := u2x1 (d758 v h) b42
  have b44 : ¬ v 44 := u4x0 (d748 v h) b42 (neg2 b47) (neg2 b41)
  have b19 : v 19 := u3x0 h.g2.c398 b44 (neg2 b50)
  have b37 : v 37 := u3x0 h.g3.c498 b44 b42
  have b23 : ¬ v 23 := u4x1 h.g1.c259 (neg2 b19) (neg2 b37) (neg2 b41)
  have b21 : v 21 := u3x0 h.g2.c422 b23 (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b13 : ¬ v 13 := u4x0 h.g0.c166 (neg2 b14) (neg2 b19) (neg2 b20)
  have b48 : v 48 := u5x1 (d798 v h) b35 (neg2 b20) (neg2 b21) b45
  exact u3x3 h.g2.c374 b13 (neg2 b47) (neg2 b48)

theorem d814 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected z)
  have b45 : ¬ v 45 := u2x0 (d807 v h) (neg2 b47)
  exact u2x2 (d813 v h) b45 (neg2 b47)

theorem d815 (v : Nat → Prop) (h : Inputs v) : v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected z
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  exact u3x3 h.g2.c416 b21 b47 (neg2 b50)

theorem d816 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b21 : v 21 := u1x0 (d815 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b43 : v 43 := u1x0 (d743 v h) 
  have b46 : v 46 := u6x0 (d585 v h) (neg2 b50) (neg2 b39) b47 (neg2 b41) (neg2 b43)
  have b23 : ¬ v 23 := u4x1 h.g1.c266 (neg2 b21) (neg2 b39) (neg2 b41)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b9 : ¬ v 9 := u4x1 h.g0.c86 (neg2 b5) (neg2 b39) (neg2 b41)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  exact u3x3 h.g1.c323 b2 b9 (neg2 b46)

theorem d817 (v : Nat → Prop) (h : Inputs v) : v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected z
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b41 : v 41 := u2x1 (d758 v h) b42
  have b39 : v 39 := u3x0 h.g3.c516 b47 b42
  exact u2x2 (d816 v h) (neg2 b39) (neg2 b41)

theorem d818 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b42 : v 42 := u1x0 (d817 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b27 : ¬ v 27 := u4x2 h.g0.c56 (neg2 b5) (neg2 b9) (neg2 b29)
  exact u3x3 h.g2.c444 b27 b47 b30

theorem d819 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 35 ∨ v 29 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b21 : v 21 := u1x0 (d815 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b19 : v 19 := u3x0 h.g2.c404 b23 (neg2 b50)
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b33 : ¬ v 33 := u4x3 h.g1.c246 (neg2 b20) (neg2 b21) (neg2 b32)
  have b36 : v 36 := u3x2 h.g3.c480 b33 b47
  have b30 : ¬ v 30 := u5x1 (d662 v h) b45 (neg2 b36) b29 b35
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b25 : v 25 := u3x0 h.g2.c432 b29 b30
  exact u4x4 h.g0.c226 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d820 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b21 : v 21 := u1x0 (d815 v h) 
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  exact u4x4 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19) (neg2 b21)

theorem d821 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 23 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b21 : v 21 := u1x0 (d815 v h) 
  have b42 : v 42 := u1x0 (d817 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b19 : v 19 := u3x0 h.g2.c404 b23 (neg2 b50)
  have b45 : ¬ v 45 := u2x0 (d820 v h) (neg2 b19)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b20) (neg2 b21)
  have b9 : v 9 := u3x1 h.g1.c323 b2 (neg2 b46)
  have b29 : ¬ v 29 := u4x0 (d818 v h) (neg2 b9) (neg2 b5) (neg2 b41)
  have b35 : v 35 := u4x1 (d819 v h) b45 b29 b23
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b35)
  exact u3x3 h.g3.c480 b33 b47 b36

theorem d822 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b50 : v 50 := u1x0 (d773 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b19 : v 19 := u3x0 h.g2.c404 b23 (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b45 : ¬ v 45 := u2x0 (d820 v h) (neg2 b19)
  have b46 : ¬ v 46 := u3x0 (d821 v h) b23 (neg2 b41)
  have b35 : v 35 := u5x0 (d583 v h) b45 b46 (neg2 b20) (neg2 b19)
  have b29 : ¬ v 29 := u4x2 (d744 v h) b47 (neg2 b35) (neg2 b41)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  exact u4x4 h.g0.c226 (neg2 b19) (neg2 b20) (neg2 b25) (neg2 b26)

theorem d823 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b42 : v 42 := u1x0 (d817 v h) 
  have b21 : v 21 := u1x0 (d815 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b23 : v 23 := u2x0 (d822 v h) (neg2 b41)
  have b36 : ¬ v 36 := u4x1 h.g1.c315 (neg2 b35) (neg2 b41) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g1.c251 (neg2 b21) (neg2 b23) (neg2 b35)
  exact u3x3 h.g3.c480 b33 b47 b36

theorem d824 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 32 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b21 : v 21 := u1x0 (d815 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b19 : ¬ v 19 := u4x0 h.g1.c242 (neg2 b21) (neg2 b31) (neg2 b33)
  have b44 : v 44 := u3x1 h.g2.c398 b19 (neg2 b50)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b2 : v 2 := u3x0 h.g1.c319 (neg2 b44) b45
  have b25 : ¬ v 25 := u4x0 h.g1.c271 (neg2 b26) (neg2 b31) (neg2 b32)
  have b5 : ¬ v 5 := u4x1 h.g0.c66 (neg2 b2) (neg2 b32) (neg2 b33)
  have b46 : v 46 := u3x2 h.g2.c430 b25 b29
  exact u3x3 h.g1.c326 b5 b47 (neg2 b46)

theorem d825 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 29 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b32 : v 32 := u3x0 h.g3.c477 b35 b36
  have b33 : v 33 := u3x0 h.g3.c486 b35 b36
  have b31 : v 31 := u3x0 h.g3.c468 b35 b36
  have b34 : v 34 := u3x0 h.g3.c495 b35 b36
  have b45 : v 45 := u5x0 (d824 v h) (neg2 b31) (neg2 b33) (neg2 b32) b29
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b8 : v 8 := u3x0 h.g2.c365 (neg2 b43) (neg2 b45)
  exact u4x4 h.g0.c145 (neg2 b6) (neg2 b8) (neg2 b33) (neg2 b34)

theorem d826 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 33 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b6 : v 6 := u3x0 h.g2.c356 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b19 : ¬ v 19 := u2x1 (d820 v h) (neg2 b45)
  have b31 : ¬ v 31 := u4x2 h.g0.c137 (neg2 b3) (neg2 b6) (neg2 b33)
  have b44 : v 44 := u3x1 h.g2.c398 b19 (neg2 b50)
  have b46 : v 46 := u3x2 h.g3.c466 b31 b35
  exact u3x3 (d792 v h) (neg2 b46) (neg2 b45) (neg2 b44)

theorem d828 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 29 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr z))
  have b21 : v 21 := u1x0 (d815 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b36 : v 36 := u3x0 (d825 v h) b29 b35
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b30 : ¬ v 30 := u5x1 (d662 v h) b45 (neg2 b36) b29 b35
  have b25 : v 25 := u3x0 h.g2.c432 b29 b30
  have b27 : v 27 := u3x0 h.g2.c450 b29 b30
  have b31 : ¬ v 31 := u4x2 h.g1.c271 (neg2 b25) (neg2 b26) (neg2 b32)
  have b19 : ¬ v 19 := u4x0 h.g0.c227 (neg2 b21) (neg2 b25) (neg2 b27)
  have b46 : v 46 := u3x2 h.g3.c466 b31 b35
  have b44 : v 44 := u3x1 h.g2.c398 b19 (neg2 b50)
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  have b2 : v 2 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d829 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr z)
  have b50 : v 50 := u1x0 (d773 v h) 
  have b43 : v 43 := u1x0 (d743 v h) 
  have b36 : v 36 := u3x0 (d825 v h) b29 b35
  have b45 : v 45 := u3x0 (d828 v h) b29 b35
  have b8 : v 8 := u3x0 h.g2.c365 (neg2 b43) (neg2 b45)
  have b3 : v 3 := u3x0 h.g2.c347 (neg2 b43) (neg2 b45)
  have b19 : ¬ v 19 := u2x1 (d820 v h) (neg2 b45)
  have b44 : v 44 := u3x1 h.g2.c398 b19 (neg2 b50)
  have b46 : ¬ v 46 := u3x0 (d792 v h) (neg2 b45) (neg2 b44)
  have b25 : v 25 := u3x0 h.g2.c430 b29 b46
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  have b28 : ¬ v 28 := u4x3 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g1.c275 (neg2 b25) (neg2 b31) (neg2 b36)
  exact u3x3 h.g2.c459 b28 b29 b30

theorem d830 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected z)
  have b42 : v 42 := u1x0 (d817 v h) 
  have b21 : v 21 := u1x0 (d815 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b23 : v 23 := u2x0 (d822 v h) (neg2 b41)
  have b35 : ¬ v 35 := u2x0 (d823 v h) (neg2 b41)
  have b29 : v 29 := u2x0 (d829 v h) b35
  have b30 : ¬ v 30 := u4x1 h.g1.c300 (neg2 b29) (neg2 b41) (neg2 b42)
  have b27 : ¬ v 27 := u4x2 h.g1.c236 (neg2 b21) (neg2 b23) (neg2 b29)
  exact u3x3 h.g2.c444 b27 b47 b30

theorem d831 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr z)
  have b50 : v 50 := u1x0 (d773 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b41 : ¬ v 41 := u1x0 (d830 v h) 
  have b42 : v 42 := u1x0 (d817 v h) 
  have b19 : ¬ v 19 := u2x1 (d820 v h) (neg2 b45)
  have b33 : ¬ v 33 := u3x1 (d826 v h) (neg2 b45) b35
  have b44 : v 44 := u3x1 h.g2.c398 b19 (neg2 b50)
  have b36 : v 36 := u3x2 h.g3.c480 b33 b47
  have b46 : ¬ v 46 := u3x0 (d792 v h) (neg2 b45) (neg2 b44)
  have b37 : v 37 := u3x0 h.g3.c502 b41 b46
  have b31 : v 31 := u3x0 h.g3.c466 b35 b46
  exact u4x4 h.g1.c305 (neg2 b31) (neg2 b36) (neg2 b37) (neg2 b42)

theorem d832 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr z)
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b41 : ¬ v 41 := u1x0 (d830 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b21 : v 21 := u1x0 (d815 v h) 
  have b42 : v 42 := u1x0 (d817 v h) 
  have b32 : v 32 := u3x0 h.g3.c475 b35 b45
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  have b36 : ¬ v 36 := u4x1 h.g1.c309 (neg2 b32) (neg2 b38) (neg2 b42)
  have b33 : v 33 := u3x0 h.g3.c486 b35 b36
  have b31 : v 31 := u3x0 h.g3.c468 b35 b36
  have b19 : ¬ v 19 := u4x0 h.g1.c242 (neg2 b21) (neg2 b31) (neg2 b33)
  have b37 : ¬ v 37 := u4x2 h.g1.c301 (neg2 b31) (neg2 b32) (neg2 b38)
  have b44 : v 44 := u3x1 h.g2.c398 b19 (neg2 b50)
  have b46 : v 46 := u3x2 h.g3.c502 b37 b41
  have b2 : v 2 := u3x0 h.g1.c319 (neg2 b44) b45
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b5) (neg2 b32) (neg2 b33)

theorem d833 (v : Nat → Prop) (h : Inputs v) : v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected z
  have b45 : ¬ v 45 := u2x0 (d831 v h) b35
  exact u2x2 (d832 v h) b45 b35

theorem d834 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr z)
  have b35 : v 35 := u1x0 (d833 v h) 
  have b50 : v 50 := u1x0 (d773 v h) 
  have b41 : ¬ v 41 := u1x0 (d830 v h) 
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  have b21 : v 21 := u1x0 (d815 v h) 
  have b38 : v 38 := u3x0 h.g3.c511 b41 b45
  have b33 : v 33 := u3x0 h.g3.c480 b47 b36
  have b23 : ¬ v 23 := u4x1 h.g1.c251 (neg2 b21) (neg2 b33) (neg2 b35)
  have b19 : v 19 := u3x0 h.g2.c404 b23 (neg2 b50)
  have b20 : v 20 := u3x0 h.g2.c413 b23 (neg2 b50)
  have b31 : ¬ v 31 := u4x2 h.g1.c242 (neg2 b19) (neg2 b21) (neg2 b33)
  have b37 : ¬ v 37 := u4x2 h.g1.c256 (neg2 b19) (neg2 b20) (neg2 b38)
  have b44 : v 44 := u3x1 h.g2.c462 b31 b36
  have b46 : v 46 := u3x2 h.g3.c502 b37 b41
  have b2 : v 2 := u3x0 h.g1.c319 (neg2 b44) b45
  have b5 : v 5 := u3x0 h.g1.c326 b47 (neg2 b46)
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20) (neg2 b21)

theorem d836 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : v 21 := u1x0 (d815 v h) 
  exact u4x4 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b20) (neg2 b21)

theorem d838 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : v 21 := u1x0 (d815 v h) 
  exact u4x4 h.g0.c41 (neg2 b5) (neg2 b9) (neg2 b21) (neg2 b23)

theorem d842 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : v 35 := u1x0 (d833 v h) 
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b33) (neg2 b35)

theorem d846 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 2 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b42 : v 42 := u1x0 (d817 v h) 
  exact u4x4 h.g0.c84 (neg2 b2) (neg2 b11) (neg2 b38) (neg2 b42)

theorem d849 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : v 21 := u1x0 (d815 v h) 
  exact u4x4 h.g0.c107 (neg2 b3) (neg2 b6) (neg2 b19) (neg2 b21)

theorem d859 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 12 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b42 : v 42 := u1x0 (d817 v h) 
  exact u4x4 h.g0.c155 (neg2 b3) (neg2 b12) (neg2 b37) (neg2 b42)

theorem d878 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : v 21 := u1x0 (d815 v h) 
  exact u4x4 h.g0.c231 (neg2 b20) (neg2 b21) (neg2 b26) (neg2 b27)

theorem d880 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 23 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : v 21 := u1x0 (d815 v h) 
  exact u4x4 h.g1.c236 (neg2 b21) (neg2 b23) (neg2 b27) (neg2 b29)

theorem d887 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b21 : v 21 := u1x0 (d815 v h) 
  have b35 : v 35 := u1x0 (d833 v h) 
  exact u4x4 h.g1.c251 (neg2 b21) (neg2 b23) (neg2 b33) (neg2 b35)

theorem d902 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b35 : v 35 := u1x0 (d833 v h) 
  exact u4x4 h.g1.c285 (neg2 b29) (neg2 b30) (neg2 b35) (neg2 b36)

theorem d903 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 25 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b42 : v 42 := u1x0 (d817 v h) 
  exact u4x4 h.g1.c290 (neg2 b25) (neg2 b30) (neg2 b37) (neg2 b42)

theorem d912 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  exact u3x3 h.g1.c326 b5 b47 (neg2 b46)

theorem d913 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr z)
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  exact u3x3 h.g1.c327 b5 b47 b11

theorem d914 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr z)
  have b43 : v 43 := u1x0 (d743 v h) 
  exact u3x3 h.g2.c346 b3 (neg2 b43) b46

theorem d915 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  exact u3x3 h.g2.c347 b3 (neg2 b43) (neg2 b45)

theorem d922 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b43 : v 43 := u1x0 (d743 v h) 
  exact u3x3 h.g2.c357 b6 (neg2 b43) b12

theorem d923 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : v 43 := u1x0 (d743 v h) 
  exact u3x3 h.g2.c365 b8 (neg2 b43) (neg2 b45)

theorem d925 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b50 : v 50 := u1x0 (d773 v h) 
  exact u3x3 h.g2.c398 b19 b44 (neg2 b50)

theorem d927 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr z)
  have b50 : v 50 := u1x0 (d773 v h) 
  exact u3x3 h.g2.c404 b19 b23 (neg2 b50)

theorem d929 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr z)
  have b50 : v 50 := u1x0 (d773 v h) 
  exact u3x3 h.g2.c413 b20 b23 (neg2 b50)

theorem d932 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr z)
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  exact u3x3 h.g2.c444 b27 b47 b30

theorem d933 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr z)
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  exact u3x3 h.g3.c478 b33 b47 b48

theorem d935 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b47 : ¬ v 47 := u1x0 (d814 v h) 
  exact u3x3 h.g3.c480 b33 b47 b36

theorem d936 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr z)
  have b41 : ¬ v 41 := u1x0 (d830 v h) 
  exact u3x3 h.g3.c502 b37 b41 b46

theorem d937 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr z)
  have b41 : ¬ v 41 := u1x0 (d830 v h) 
  exact u3x3 h.g3.c511 b38 b41 b45

theorem d945 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 13 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : v 35 := u1x0 (d833 v h) 
  exact u5x5 (d559 v h) (neg2 b29) (neg2 b35) (neg2 b17) (neg2 b13) b44

theorem d959 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 30 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : ¬ v 41 := u1x0 (d830 v h) 
  exact u4x4 (d784 v h) b41 (neg2 b26) b45 (neg2 b30)

theorem d961 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 23 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b30 : ¬ v 30 := u3x0 (d902 v h) (neg2 b29) (neg2 b36)
  have b27 : ¬ v 27 := u3x0 (d880 v h) (neg2 b23) (neg2 b29)
  exact u2x2 (d932 v h) b27 b30

end Cached8101.SixAnchor
