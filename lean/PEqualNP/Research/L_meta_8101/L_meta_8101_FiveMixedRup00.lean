import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveMixedInput

namespace Cached8101.FiveSixSeven

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d631 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b7 : v 7 := u2x1 h.g3.c596 (neg2 b66)
  have b8 : v 8 := u2x1 h.g4.c599 (neg2 b66)
  exact u4x4 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d634 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 43 ∨ v 44 ∨ ¬ v 29 ∨ ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  exact u4x4 h.g1.c211 (neg2 b15) (neg2 b16) (neg2 b29) (neg2 b30)

theorem d636 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 45 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b19 : v 19 := u2x1 h.g4.c620 (neg2 b69)
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b3 : v 3 := u3x0 h.g1.c316 b43 b45
  have b15 : v 15 := u3x0 h.g1.c325 b43 b45
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d640 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 45 ∨ ¬ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b19 : v 19 := u2x1 h.g4.c620 (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b7) (neg2 b9) (neg2 b19)
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b44 : v 44 := u3x1 h.g1.c362 b2 (neg2 b45)
  have b11 : v 11 := u3x1 h.g1.c368 b2 (neg2 b45)
  have b14 : v 14 := u3x2 h.g2.c465 b8 (neg2 b44)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b9) (neg2 b11) (neg2 b19)
  have b21 : ¬ v 21 := u4x3 h.g0.c125 (neg2 b10) (neg2 b14) (neg2 b19)
  exact u3x3 h.g2.c477 b18 b20 b21

theorem d641 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 2 ∨ v 8 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u2x1 h.g4.c620 (neg2 b69)
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b26 : v 26 := u2x1 h.g4.c623 (neg2 b69)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b46 : v 46 := u3x2 h.g2.c382 b23 (neg2 b49)
  have b28 : v 28 := u3x2 h.g2.c384 b23 (neg2 b49)
  have b44 : ¬ v 44 := u3x1 h.g2.c464 b8 (neg2 b46)
  have b21 : ¬ v 21 := u4x1 h.g1.c209 (neg2 b19) (neg2 b26) (neg2 b28)
  exact u3x3 h.g1.c372 b16 b44 b21

theorem d642 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b19 : v 19 := u2x1 h.g4.c620 (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b7) (neg2 b9) (neg2 b19)
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b14 : v 14 := u3x2 h.g2.c462 b8 b49
  have b21 : v 21 := u3x2 h.g2.c471 b18 b49
  exact u4x4 h.g0.c125 (neg2 b10) (neg2 b14) (neg2 b19) (neg2 b21)

theorem d643 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b26 : v 26 := u2x1 h.g4.c623 (neg2 b69)
  have b19 : v 19 := u2x1 h.g4.c620 (neg2 b69)
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b49 : v 49 := u3x0 (d642 v h) (neg2 b7) (neg2 b69)
  have b2 : ¬ v 2 := u4x1 (d641 v h) (neg2 b49) b8 (neg2 b69)
  have b45 : ¬ v 45 := u4x1 (d640 v h) b2 (neg2 b7) (neg2 b69)
  have b43 : v 43 := u3x0 (d636 v h) b45 (neg2 b69)
  have b22 : v 22 := u3x0 h.g1.c337 (neg2 b49) b45
  have b46 : v 46 := u3x2 h.g1.c364 b2 (neg2 b43)
  have b15 : ¬ v 15 := u4x0 h.g0.c193 (neg2 b19) (neg2 b22) (neg2 b26)
  have b12 : v 12 := u3x1 h.g2.c467 b8 (neg2 b46)
  have b20 : v 20 := u3x1 h.g1.c331 b15 b45
  exact u4x4 h.g0.c124 (neg2 b10) (neg2 b12) (neg2 b19) (neg2 b20)

theorem d644 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 2 ∨ v 8 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u2x0 (d643 v h) (neg2 b69)
  have b66 : ¬ v 66 := u2x0 (d631 v h) (neg2 b69)
  have b64 : ¬ v 64 := u3x0 h.g3.c597 (neg2 b43) b7
  have b46 : v 46 := u3x2 h.g1.c364 b2 (neg2 b43)
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  exact u3x3 h.g4.c601 (neg2 b65) (neg2 b46) b8

theorem d645 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 8 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u2x0 (d643 v h) (neg2 b69)
  have b66 : ¬ v 66 := u2x0 (d631 v h) (neg2 b69)
  have b43 : ¬ v 43 := u4x0 (d644 v h) b2 b8 (neg2 b69)
  have b45 : v 45 := u3x1 (d636 v h) b43 (neg2 b69)
  have b65 : ¬ v 65 := u3x0 h.g3.c598 (neg2 b45) b7
  have b44 : v 44 := u3x1 h.g1.c362 b2 (neg2 b45)
  have b64 : v 64 := u3x0 h.g3.c595 b65 b66
  exact u3x3 h.g4.c600 (neg2 b64) (neg2 b44) b8

theorem d646 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b7 : ¬ v 7 := u2x0 (d643 v h) (neg2 b69)
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b2 : v 2 := u3x0 (d645 v h) b8 (neg2 b69)
  have b49 : ¬ v 49 := u4x0 (d641 v h) (neg2 b2) b8 (neg2 b69)
  have b13 : v 13 := u3x2 h.g2.c453 b7 b49
  have b14 : v 14 := u3x2 h.g2.c462 b8 b49
  exact u4x4 h.g0.c20 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d648 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b40 : v 40 := u2x1 h.g4.c626 (neg2 b69)
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b8 : v 8 := u2x0 (d646 v h) (neg2 b69)
  have b39 : ¬ v 39 := u4x2 h.g0.c184 (neg2 b8) (neg2 b10) (neg2 b40)
  have b19 : v 19 := u2x1 h.g4.c620 (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c121 (neg2 b8) (neg2 b10) (neg2 b19)
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b9) (neg2 b13) (neg2 b40)
  have b20 : v 20 := u3x1 h.g2.c477 b18 b21
  have b41 : v 41 := u3x1 h.g2.c495 b39 b42
  exact u4x4 h.g1.c250 (neg2 b19) (neg2 b20) (neg2 b40) (neg2 b41)

theorem d649 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected z)
  have b9 : v 9 := u2x1 h.g4.c614 (neg2 b69)
  have b10 : v 10 := u2x1 h.g4.c617 (neg2 b69)
  have b19 : v 19 := u2x1 h.g4.c620 (neg2 b69)
  have b40 : v 40 := u2x1 h.g4.c626 (neg2 b69)
  have b7 : ¬ v 7 := u2x0 (d643 v h) (neg2 b69)
  have b8 : v 8 := u2x0 (d646 v h) (neg2 b69)
  have b18 : ¬ v 18 := u4x2 h.g0.c121 (neg2 b8) (neg2 b10) (neg2 b19)
  have b39 : ¬ v 39 := u4x2 h.g0.c184 (neg2 b8) (neg2 b10) (neg2 b40)
  have b13 : ¬ v 13 := u2x0 (d648 v h) (neg2 b69)
  have b11 : v 11 := u3x1 h.g2.c459 b7 b13
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b9) (neg2 b11) (neg2 b19)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b9) (neg2 b11) (neg2 b40)
  have b21 : v 21 := u3x2 h.g2.c477 b18 b20
  have b42 : v 42 := u3x2 h.g2.c495 b39 b41
  exact u4x4 h.g1.c251 (neg2 b19) (neg2 b21) (neg2 b40) (neg2 b42)

theorem d651 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 50 ∨ v 20 ∨ ¬ v 19 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u3x0 h.g3.c527 (neg2 b49) (neg2 b50)
  have b23 : v 23 := u3x0 h.g2.c383 (neg2 b49) (neg2 b50)
  have b22 : v 22 := u3x0 h.g1.c338 (neg2 b49) (neg2 b50)
  have b16 : ¬ v 16 := u4x0 h.g0.c198 (neg2 b19) (neg2 b23) (neg2 b26)
  have b2 : ¬ v 2 := u4x0 h.g0.c51 (neg2 b9) (neg2 b23) (neg2 b26)
  have b46 : v 46 := u3x2 h.g1.c376 b16 b20
  have b44 : v 44 := u3x1 h.g1.c363 b2 b13
  have b43 : ¬ v 43 := u3x1 h.g1.c366 b2 b13
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b10 : v 10 := u3x0 h.g3.c509 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c130 (neg2 b3) (neg2 b10) (neg2 b22) (neg2 b26)

theorem d652 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 29 ∨ v 43 ∨ ¬ v 32 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b8 : v 8 := u3x0 h.g2.c461 b49 (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  exact u4x4 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b29) (neg2 b32)

theorem d655 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 27 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x0 h.g1.c335 b43 (neg2 b50)
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  exact u4x4 h.g0.c131 (neg2 b3) (neg2 b12) (neg2 b22) (neg2 b27)

theorem d656 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 35 ∨ ¬ v 47 ∨ ¬ v 51 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g3.c552 (neg2 b55) (neg2 b51)
  have b15 : v 15 := u3x2 h.g3.c546 (neg2 b55) (neg2 b47)
  exact u4x4 h.g1.c216 (neg2 b15) (neg2 b21) (neg2 b29) (neg2 b35)

theorem d657 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 27 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g3.c550 (neg2 b56) (neg2 b50)
  have b3 : v 3 := u3x2 h.g3.c544 (neg2 b56) (neg2 b46)
  exact u4x4 h.g0.c131 (neg2 b3) (neg2 b12) (neg2 b22) (neg2 b27)

theorem d658 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 49 ∨ v 48 ∨ ¬ v 50 ∨ ¬ v 21 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b8 : v 8 := u3x0 h.g2.c461 b49 (neg2 b46)
  have b10 : ¬ v 10 := u4x3 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8)
  have b51 : v 51 := u3x1 h.g3.c506 b10 (neg2 b46)
  have b44 : ¬ v 44 := u3x1 h.g3.c509 b10 (neg2 b46)
  have b12 : v 12 := u3x1 h.g3.c512 b10 (neg2 b46)
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b23 : v 23 := u3x0 h.g1.c380 b44 (neg2 b50)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b26 : ¬ v 26 := u4x3 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b23)
  have b5 : v 5 := u3x0 h.g2.c414 b11 b13
  have b27 : v 27 := u3x1 h.g3.c530 b26 (neg2 b50)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b47 : v 47 := u3x1 h.g2.c415 b6 b48
  have b35 : v 35 := u3x2 h.g2.c390 b30 b44
  have b55 : ¬ v 55 := u5x0 (d656 v h) (neg2 b35) (neg2 b47) (neg2 b51) (neg2 b21)
  have b56 : ¬ v 56 := u5x0 (d657 v h) (neg2 b27) (neg2 b12) (neg2 b46) (neg2 b50)
  have b57 : v 57 := u3x2 h.g3.c541 b55 b56
  have b3 : v 3 := u2x1 h.g3.c542 (neg2 b57)
  have b22 : v 22 := u2x1 h.g3.c548 (neg2 b57)
  exact u4x4 h.g0.c131 (neg2 b3) (neg2 b12) (neg2 b22) (neg2 b27)

theorem d659 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 11 ∨ ¬ v 16 ∨ v 46 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b23 : ¬ v 23 := u4x2 h.g0.c198 (neg2 b16) (neg2 b19) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b9) (neg2 b11) (neg2 b26)
  exact u3x3 h.g2.c385 b23 b27 b46

theorem d660 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 18 ∨ ¬ v 21 ∨ ¬ v 19 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b50 : v 50 := u3x2 h.g2.c475 b18 b20
  have b48 : ¬ v 48 := u3x2 h.g2.c476 b18 b20
  have b49 : ¬ v 49 := u6x0 (d651 v h) (neg2 b50) b20 (neg2 b19) b13 (neg2 b9)
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b46 : ¬ v 46 := u7x0 (d658 v h) b49 b48 (neg2 b50) (neg2 b21) b13 (neg2 b9)
  have b16 : v 16 := u3x0 h.g1.c376 b20 b46
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b44 : v 44 := u3x1 h.g1.c363 b2 b13
  have b11 : v 11 := u3x1 h.g1.c369 b2 b13
  have b26 : ¬ v 26 := u6x0 (d659 v h) (neg2 b11) (neg2 b16) b46 (neg2 b19) (neg2 b9)
  have b68 : ¬ v 68 := u3x0 h.g4.c625 (neg2 b50) b26
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b10 : v 10 := u3x2 h.g4.c618 (neg2 b67) (neg2 b44)
  have b14 : ¬ v 14 := u4x1 h.g0.c125 (neg2 b10) (neg2 b19) (neg2 b21)
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  exact u3x3 h.g2.c462 b8 b49 b14

theorem d661 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 47 ∨ v 46 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  have b26 : ¬ v 26 := u4x3 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b24)
  have b51 : v 51 := u3x1 h.g3.c524 b26 (neg2 b50)
  have b49 : ¬ v 49 := u3x1 h.g3.c527 b26 (neg2 b50)
  have b30 : v 30 := u3x0 h.g2.c391 (neg2 b51) b46
  have b48 : ¬ v 48 := u3x2 h.g2.c470 b18 b49
  have b31 : ¬ v 31 := u4x3 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b30)
  exact u3x3 h.g2.c433 b31 b47 b48

theorem d662 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 34 ∨ ¬ v 48 ∨ ¬ v 52 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x2 h.g3.c547 (neg2 b56) (neg2 b48)
  have b29 : v 29 := u3x2 h.g3.c553 (neg2 b56) (neg2 b52)
  exact u4x4 h.g1.c215 (neg2 b15) (neg2 b20) (neg2 b29) (neg2 b34)

theorem d663 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 28 ∨ ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g3.c543 (neg2 b55) (neg2 b44)
  have b22 : v 22 := u3x2 h.g3.c549 (neg2 b55) (neg2 b49)
  exact u4x4 h.g0.c132 (neg2 b3) (neg2 b14) (neg2 b22) (neg2 b28)

theorem d664 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 16 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 20 ∨ v 18 ∨ ¬ v 21 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b44 : v 44 := u3x1 h.g1.c370 b16 b46
  have b47 : ¬ v 47 := u3x1 h.g1.c373 b16 b46
  have b50 : ¬ v 50 := u7x0 (d661 v h) b47 b46 (neg2 b2) (neg2 b5) b18 (neg2 b9)
  have b8 : v 8 := u3x0 h.g2.c463 (neg2 b44) b50
  have b49 : v 49 := u3x1 h.g2.c469 b18 b50
  have b10 : ¬ v 10 := u4x3 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b8)
  have b23 : v 23 := u3x0 h.g2.c382 (neg2 b49) b46
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b48 : v 48 := u3x2 h.g2.c415 b6 b47
  have b26 : ¬ v 26 := u4x3 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b23)
  have b31 : v 31 := u3x0 h.g2.c434 b47 (neg2 b52)
  have b28 : v 28 := u3x2 h.g3.c528 b26 (neg2 b49)
  have b30 : ¬ v 30 := u4x2 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b31)
  have b34 : v 34 := u3x1 h.g2.c395 b30 (neg2 b52)
  have b56 : ¬ v 56 := u5x0 (d662 v h) (neg2 b34) (neg2 b48) (neg2 b52) (neg2 b20)
  have b55 : ¬ v 55 := u5x0 (d663 v h) (neg2 b28) (neg2 b14) (neg2 b49) (neg2 b44)
  have b57 : v 57 := u3x2 h.g3.c541 b55 b56
  have b3 : v 3 := u2x1 h.g3.c542 (neg2 b57)
  have b15 : v 15 := u2x1 h.g3.c545 (neg2 b57)
  exact u4x4 h.g0.c111 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d665 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 46 ∨ v 16 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 21 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u3x1 h.g3.c506 b10 (neg2 b46)
  have b44 : ¬ v 44 := u3x1 h.g3.c509 b10 (neg2 b46)
  have b48 : ¬ v 48 := u3x2 h.g1.c371 b16 b44
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b50 : v 50 := u3x2 h.g2.c481 b32 (neg2 b51)
  have b23 : v 23 := u3x0 h.g1.c380 b44 (neg2 b50)
  have b49 : v 49 := u7x1 (d658 v h) (neg2 b46) b48 (neg2 b50) (neg2 b21) b13 (neg2 b9)
  have b26 : ¬ v 26 := u4x3 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b23)
  exact u3x3 h.g3.c527 b26 (neg2 b49) (neg2 b50)

theorem d666 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 21 ∨ ¬ v 9 ∨ ¬ v 19 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u6x0 (d660 v h) b18 (neg2 b21) (neg2 b19) b13 (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c40 (neg2 b9) (neg2 b19) (neg2 b20)
  have b5 : v 5 := u3x0 h.g2.c414 b11 b13
  have b7 : v 7 := u3x0 h.g2.c459 b11 b13
  have b2 : v 2 := u3x0 h.g1.c369 b11 b13
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b46 : v 46 := u9x0 (d664 v h) b16 (neg2 b2) (neg2 b7) (neg2 b5) (neg2 b20) b18 (neg2 b21) (neg2 b9)
  have b10 : v 10 := u9x0 (d665 v h) (neg2 b46) b16 (neg2 b2) (neg2 b7) (neg2 b5) (neg2 b21) b13 (neg2 b9)
  have b14 : ¬ v 14 := u4x1 h.g0.c125 (neg2 b10) (neg2 b19) (neg2 b21)
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b12 : ¬ v 12 := u4x1 h.g0.c124 (neg2 b10) (neg2 b19) (neg2 b20)
  exact u3x3 h.g2.c468 b8 b12 b14

theorem d667 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b14 : ¬ v 14 := u4x1 h.g0.c125 (neg2 b10) (neg2 b19) (neg2 b21)
  have b12 : ¬ v 12 := u4x3 h.g0.c19 (neg2 b9) (neg2 b11) (neg2 b10)
  have b8 : ¬ v 8 := u4x0 h.g0.c121 (neg2 b10) (neg2 b18) (neg2 b19)
  exact u3x3 h.g2.c468 b8 b12 b14

theorem d668 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 21 ∨ ¬ v 19 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b18 : v 18 := u5x0 (d666 v h) (neg2 b21) (neg2 b9) (neg2 b19) b13
  have b7 : ¬ v 7 := u4x0 h.g0.c37 (neg2 b9) (neg2 b18) (neg2 b19)
  have b11 : v 11 := u3x1 h.g2.c459 b7 b13
  have b10 : ¬ v 10 := u6x0 (d667 v h) (neg2 b11) (neg2 b18) (neg2 b21) (neg2 b19) (neg2 b9)
  have b49 : v 49 := u3x1 h.g2.c453 b7 b13
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b9) (neg2 b11) (neg2 b19)
  have b50 : ¬ v 50 := u6x1 (d651 v h) (neg2 b49) b20 (neg2 b19) b13 (neg2 b9)
  have b44 : ¬ v 44 := u3x1 h.g3.c510 b10 b14
  have b51 : v 51 := u3x1 h.g3.c507 b10 b14
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b32 : v 32 := u3x0 h.g2.c481 (neg2 b51) b50
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b35 : ¬ v 35 := u4x3 h.g1.c228 (neg2 b18) (neg2 b21) (neg2 b32)
  have b46 : v 46 := u3x2 h.g1.c376 b16 b20
  have b48 : ¬ v 48 := u3x2 h.g1.c377 b16 b20
  have b30 : v 30 := u3x0 h.g2.c393 (neg2 b51) b35
  have b31 : v 31 := u3x0 h.g2.c438 (neg2 b51) b35
  have b68 : ¬ v 68 := u3x0 h.g4.c619 (neg2 b46) b10
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b23 : ¬ v 23 := u4x0 h.g1.c259 (neg2 b24) (neg2 b30) (neg2 b31)
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  have b28 : v 28 := u3x2 h.g2.c384 b23 (neg2 b49)
  exact u4x4 h.g1.c209 (neg2 b19) (neg2 b21) (neg2 b26) (neg2 b28)

theorem d669 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 9 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b18 : v 18 := u5x0 (d666 v h) (neg2 b21) (neg2 b9) (neg2 b19) b13
  have b7 : ¬ v 7 := u4x0 h.g0.c37 (neg2 b9) (neg2 b18) (neg2 b19)
  have b49 : v 49 := u3x1 h.g2.c453 b7 b13
  have b11 : v 11 := u3x1 h.g2.c459 b7 b13
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b9) (neg2 b11) (neg2 b19)
  have b50 : ¬ v 50 := u6x1 (d651 v h) (neg2 b49) b20 (neg2 b19) b13 (neg2 b9)
  have b10 : ¬ v 10 := u6x0 (d667 v h) (neg2 b11) (neg2 b18) (neg2 b21) (neg2 b19) (neg2 b9)
  have b14 : v 14 := u5x0 (d668 v h) (neg2 b21) (neg2 b19) b13 (neg2 b9)
  have b8 : ¬ v 8 := u4x0 h.g0.c123 (neg2 b14) (neg2 b18) (neg2 b21)
  have b44 : ¬ v 44 := u3x1 h.g2.c463 b8 b50
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b46 : v 46 := u3x2 h.g1.c376 b16 b20
  have b68 : ¬ v 68 := u3x0 h.g4.c619 (neg2 b46) b10
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  have b28 : ¬ v 28 := u4x3 h.g1.c209 (neg2 b19) (neg2 b21) (neg2 b26)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u3x3 h.g2.c384 b23 (neg2 b49) b28

theorem d670 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 28 ∨ ¬ v 14 ∨ ¬ v 44 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  exact u4x4 h.g0.c141 (neg2 b6) (neg2 b14) (neg2 b24) (neg2 b28)

theorem d671 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g3.c580 (neg2 b62) (neg2 b45)
  have b31 : v 31 := u3x2 h.g3.c589 (neg2 b62) (neg2 b52)
  exact u4x4 h.g0.c77 (neg2 b5) (neg2 b11) (neg2 b31) (neg2 b34)

theorem d672 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 28 ∨ ¬ v 14 ∨ ¬ v 44 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b24 : v 24 := u3x2 h.g3.c585 (neg2 b61) (neg2 b49)
  have b6 : v 6 := u3x2 h.g3.c582 (neg2 b61) (neg2 b44)
  exact u4x4 h.g0.c141 (neg2 b6) (neg2 b14) (neg2 b24) (neg2 b28)

theorem d673 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b21 : ¬ v 21 := u4x0 (d669 v h) (neg2 b19) (neg2 b9) b13
  have b7 : ¬ v 7 := u4x0 h.g0.c37 (neg2 b9) (neg2 b18) (neg2 b19)
  have b49 : v 49 := u3x1 h.g2.c453 b7 b13
  have b43 : ¬ v 43 := u3x1 h.g2.c456 b7 b13
  have b11 : v 11 := u3x1 h.g2.c459 b7 b13
  have b15 : v 15 := u3x0 h.g1.c327 b43 b21
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b9) (neg2 b11) (neg2 b19)
  have b50 : ¬ v 50 := u6x1 (d651 v h) (neg2 b49) b20 (neg2 b19) b13 (neg2 b9)
  have b16 : v 16 := u3x0 h.g1.c378 b20 b21
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b44 : v 44 := u3x1 h.g1.c363 b2 b13
  have b8 : v 8 := u3x0 h.g2.c463 (neg2 b44) b50
  have b10 : ¬ v 10 := u4x1 h.g0.c121 (neg2 b8) (neg2 b18) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g0.c108 (neg2 b8) (neg2 b15) (neg2 b18)
  have b46 : ¬ v 46 := u3x2 h.g3.c509 b10 (neg2 b44)
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b45 : v 45 := u3x2 h.g1.c316 b3 b43
  have b26 : ¬ v 26 := u6x0 (d659 v h) (neg2 b11) (neg2 b16) b46 (neg2 b19) (neg2 b9)
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b28 : v 28 := u3x2 h.g3.c528 b26 (neg2 b49)
  have b30 : ¬ v 30 := u4x3 h.g1.c211 (neg2 b15) (neg2 b16) (neg2 b29)
  have b34 : v 34 := u3x1 h.g2.c395 b30 (neg2 b52)
  have b62 : ¬ v 62 := u5x0 (d671 v h) (neg2 b34) (neg2 b45) (neg2 b52) (neg2 b11)
  have b61 : ¬ v 61 := u5x0 (d672 v h) (neg2 b28) (neg2 b14) (neg2 b44) (neg2 b49)
  have b63 : v 63 := u3x2 h.g3.c577 b61 b62
  have b5 : v 5 := u2x1 h.g3.c578 (neg2 b63)
  have b31 : v 31 := u2x1 h.g3.c587 (neg2 b63)
  exact u4x4 h.g0.c77 (neg2 b5) (neg2 b11) (neg2 b31) (neg2 b34)

theorem d674 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 44 ∨ ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 20 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : ¬ v 46 := u3x2 h.g3.c509 b10 (neg2 b44)
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b23 : v 23 := u3x0 h.g2.c382 (neg2 b49) b46
  have b31 : v 31 := u3x0 h.g2.c434 b47 (neg2 b52)
  have b26 : ¬ v 26 := u4x3 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b23)
  have b24 : ¬ v 24 := u4x3 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23)
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b28 : v 28 := u3x2 h.g3.c528 b26 (neg2 b49)
  have b48 : v 48 := u3x2 h.g2.c424 b24 b47
  have b34 : v 34 := u3x1 h.g2.c485 b32 (neg2 b52)
  have b55 : ¬ v 55 := u5x0 (d663 v h) (neg2 b28) (neg2 b14) (neg2 b49) (neg2 b44)
  have b56 : ¬ v 56 := u5x0 (d662 v h) (neg2 b34) (neg2 b48) (neg2 b52) (neg2 b20)
  have b57 : v 57 := u3x2 h.g3.c541 b55 b56
  have b3 : v 3 := u2x1 h.g3.c542 (neg2 b57)
  have b22 : v 22 := u2x1 h.g3.c548 (neg2 b57)
  exact u4x4 h.g0.c132 (neg2 b3) (neg2 b14) (neg2 b22) (neg2 b28)

theorem d675 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b21 : ¬ v 21 := u4x0 (d669 v h) (neg2 b19) (neg2 b9) b13
  have b18 : ¬ v 18 := u4x0 (d673 v h) (neg2 b19) b13 (neg2 b9)
  have b49 : v 49 := u3x1 h.g2.c471 b18 b21
  have b47 : ¬ v 47 := u3x1 h.g2.c474 b18 b21
  have b20 : v 20 := u3x1 h.g2.c477 b18 b21
  have b5 : v 5 := u3x0 h.g2.c408 b47 b13
  have b11 : ¬ v 11 := u4x1 h.g0.c40 (neg2 b9) (neg2 b19) (neg2 b20)
  have b7 : v 7 := u3x0 h.g2.c459 b11 b13
  have b2 : v 2 := u3x0 h.g1.c369 b11 b13
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b44 : v 44 := u3x1 h.g1.c372 b16 b21
  have b10 : v 10 := u9x0 (d674 v h) (neg2 b44) (neg2 b2) (neg2 b7) (neg2 b5) (neg2 b20) b47 (neg2 b49) (neg2 b9)
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b46 : ¬ v 46 := u3x2 h.g2.c464 b8 (neg2 b44)
  exact u7x7 (d661 v h) (neg2 b50) b47 b46 (neg2 b2) (neg2 b5) b18 (neg2 b9)

theorem d676 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 50 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b26 : v 26 := u3x0 h.g3.c527 (neg2 b49) (neg2 b50)
  have b23 : v 23 := u3x0 h.g2.c383 (neg2 b49) (neg2 b50)
  exact u4x4 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b23) (neg2 b26)

theorem d677 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 2 ∨ v 8 ∨ ¬ v 44 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u3x2 h.g2.c464 b8 (neg2 b44)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b27 : v 27 := u3x1 h.g2.c385 b23 b46
  have b11 : ¬ v 11 := u4x1 h.g0.c61 (neg2 b9) (neg2 b26) (neg2 b27)
  have b5 : v 5 := u3x0 h.g2.c414 b11 b13
  have b6 : ¬ v 6 := u4x2 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b10)
  have b24 : ¬ v 24 := u4x2 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b26)
  have b63 : ¬ v 63 := u2x0 h.g3.c581 b6
  have b61 : ¬ v 61 := u3x0 h.g3.c582 (neg2 b44) b6
  have b62 : ¬ v 62 := u3x0 h.g3.c586 (neg2 b50) b24
  exact u3x3 h.g3.c577 b61 b62 b63

theorem d678 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 48 ∨ ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x2 h.g3.c547 (neg2 b56) (neg2 b48)
  have b22 : v 22 := u3x2 h.g3.c550 (neg2 b56) (neg2 b50)
  exact u4x4 h.g0.c194 (neg2 b15) (neg2 b20) (neg2 b22) (neg2 b27)

theorem d679 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 35 ∨ ¬ v 51 ∨ ¬ v 14 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g3.c543 (neg2 b55) (neg2 b44)
  have b29 : v 29 := u3x2 h.g3.c552 (neg2 b55) (neg2 b51)
  exact u4x4 h.g0.c153 (neg2 b3) (neg2 b14) (neg2 b29) (neg2 b35)

theorem d680 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b46 : ¬ v 46 := u3x2 h.g2.c464 b8 (neg2 b44)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b14 : v 14 := u3x2 h.g2.c465 b8 (neg2 b44)
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b49 : ¬ v 49 := u4x0 (d676 v h) (neg2 b2) (neg2 b50) (neg2 b9)
  have b26 : ¬ v 26 := u7x0 (d677 v h) (neg2 b2) b8 (neg2 b44) (neg2 b10) b13 (neg2 b9)
  have b51 : v 51 := u3x1 h.g3.c524 b26 (neg2 b50)
  have b27 : v 27 := u3x1 h.g3.c530 b26 (neg2 b50)
  have b68 : ¬ v 68 := u3x0 h.g4.c625 (neg2 b50) b26
  have b30 : v 30 := u3x0 h.g2.c391 (neg2 b51) b46
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b32 : ¬ v 32 := u4x3 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b30)
  have b47 : ¬ v 47 := u3x1 h.g4.c621 (neg2 b67) b19
  have b52 : ¬ v 52 := u3x2 h.g2.c479 b32 b49
  have b35 : v 35 := u3x2 h.g2.c480 b32 b49
  have b5 : v 5 := u3x0 h.g2.c408 b47 b13
  have b20 : v 20 := u3x1 h.g3.c520 b19 b52
  have b6 : ¬ v 6 := u4x2 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b10)
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b56 : ¬ v 56 := u5x0 (d678 v h) (neg2 b48) (neg2 b20) (neg2 b27) (neg2 b50)
  have b55 : ¬ v 55 := u5x0 (d679 v h) (neg2 b35) (neg2 b51) (neg2 b14) (neg2 b44)
  have b57 : v 57 := u3x2 h.g3.c541 b55 b56
  have b3 : v 3 := u2x1 h.g3.c542 (neg2 b57)
  have b29 : v 29 := u2x1 h.g3.c551 (neg2 b57)
  exact u4x4 h.g0.c153 (neg2 b3) (neg2 b14) (neg2 b29) (neg2 b35)

theorem d681 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 11 ∨ ¬ v 50 ∨ v 19 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b27 : v 27 := u3x1 h.g3.c530 b26 (neg2 b50)
  have b68 : ¬ v 68 := u3x0 h.g4.c625 (neg2 b50) b26
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b47 : ¬ v 47 := u3x1 h.g4.c621 (neg2 b67) b19
  have b5 : v 5 := u3x0 h.g2.c408 b47 b13
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  exact u4x4 h.g0.c56 (neg2 b5) (neg2 b11) (neg2 b24) (neg2 b27)

theorem d682 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b2 : ¬ v 2 := u6x0 (d680 v h) (neg2 b7) (neg2 b44) (neg2 b10) b13 (neg2 b9)
  have b43 : ¬ v 43 := u3x1 h.g1.c366 b2 b13
  have b11 : v 11 := u3x1 h.g1.c369 b2 b13
  have b22 : v 22 := u3x0 h.g1.c335 b43 (neg2 b50)
  have b26 : v 26 := u5x0 (d681 v h) (neg2 b11) (neg2 b50) b19 b13
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b9) (neg2 b11) (neg2 b26)
  have b3 : ¬ v 3 := u4x0 h.g0.c130 (neg2 b10) (neg2 b22) (neg2 b26)
  have b24 : v 24 := u3x0 h.g2.c431 b27 (neg2 b50)
  have b45 : v 45 := u3x2 h.g1.c316 b3 b43
  have b6 : ¬ v 6 := u4x0 h.g0.c139 (neg2 b10) (neg2 b24) (neg2 b26)
  have b5 : ¬ v 5 := u4x0 h.g0.c55 (neg2 b9) (neg2 b24) (neg2 b26)
  have b63 : ¬ v 63 := u2x0 h.g3.c581 b6
  have b61 : ¬ v 61 := u3x0 h.g3.c582 (neg2 b44) b6
  have b62 : ¬ v 62 := u3x0 h.g3.c580 (neg2 b45) b5
  exact u3x3 h.g3.c577 b61 b62 b63

theorem d683 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 43 ∨ ¬ v 49 ∨ ¬ v 44 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u3x0 h.g3.c527 (neg2 b49) (neg2 b50)
  have b22 : v 22 := u3x0 h.g1.c338 (neg2 b49) (neg2 b50)
  have b24 : v 24 := u3x0 h.g2.c428 (neg2 b49) (neg2 b50)
  have b3 : ¬ v 3 := u4x0 h.g0.c130 (neg2 b10) (neg2 b22) (neg2 b26)
  have b6 : ¬ v 6 := u4x0 h.g0.c139 (neg2 b10) (neg2 b24) (neg2 b26)
  have b5 : ¬ v 5 := u4x0 h.g0.c55 (neg2 b9) (neg2 b24) (neg2 b26)
  have b45 : v 45 := u3x2 h.g1.c316 b3 b43
  have b63 : ¬ v 63 := u2x0 h.g3.c581 b6
  have b61 : ¬ v 61 := u3x0 h.g3.c582 (neg2 b44) b6
  have b62 : ¬ v 62 := u3x0 h.g3.c580 (neg2 b45) b5
  exact u3x3 h.g3.c577 b61 b62 b63

theorem d684 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 26 ∨ ¬ v 49 ∨ ¬ v 44 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  exact u4x4 h.g0.c139 (neg2 b6) (neg2 b10) (neg2 b24) (neg2 b26)

theorem d685 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u5x0 (d682 v h) (neg2 b44) (neg2 b10) b13 (neg2 b9)
  have b49 : v 49 := u3x1 h.g2.c453 b7 b13
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b48 : v 48 := u5x0 (d684 v h) (neg2 b26) (neg2 b49) (neg2 b44) (neg2 b10)
  have b47 : ¬ v 47 := u3x1 h.g3.c518 b19 (neg2 b48)
  have b5 : v 5 := u3x0 h.g2.c408 b47 b13
  have b6 : ¬ v 6 := u4x2 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b10)
  have b24 : ¬ v 24 := u4x2 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b26)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b28 : v 28 := u3x2 h.g2.c426 b24 b47
  exact u4x4 h.g0.c146 (neg2 b10) (neg2 b14) (neg2 b26) (neg2 b28)

theorem d686 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 28 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g3.c567 (neg2 b58) (neg2 b49)
  have b16 : v 16 := u3x2 h.g3.c564 (neg2 b58) (neg2 b47)
  exact u4x4 h.g0.c200 (neg2 b16) (neg2 b21) (neg2 b23) (neg2 b28)

theorem d687 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 45 ∨ ¬ v 34 ∨ ¬ v 52 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g3.c562 (neg2 b59) (neg2 b45)
  have b30 : v 30 := u3x2 h.g3.c571 (neg2 b59) (neg2 b52)
  exact u4x4 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d688 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b7 : ¬ v 7 := u5x0 (d682 v h) (neg2 b44) (neg2 b10) b13 (neg2 b9)
  have b49 : v 49 := u3x1 h.g2.c453 b7 b13
  have b43 : ¬ v 43 := u3x1 h.g2.c456 b7 b13
  have b11 : v 11 := u3x1 h.g2.c459 b7 b13
  have b12 : ¬ v 12 := u4x3 h.g0.c19 (neg2 b9) (neg2 b11) (neg2 b10)
  have b50 : ¬ v 50 := u6x0 (d683 v h) b43 (neg2 b49) (neg2 b44) (neg2 b10) (neg2 b9)
  have b8 : v 8 := u3x0 h.g2.c463 (neg2 b44) b50
  have b26 : ¬ v 26 := u5x0 (d685 v h) (neg2 b44) (neg2 b10) b13 (neg2 b9)
  have b28 : v 28 := u3x2 h.g3.c528 b26 (neg2 b49)
  have b67 : ¬ v 67 := u3x0 h.g4.c624 (neg2 b49) b26
  have b52 : v 52 := u3x2 h.g3.c526 b26 (neg2 b49)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b48 : ¬ v 48 := u3x1 h.g4.c622 (neg2 b68) b19
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  have b14 : ¬ v 14 := u5x2 (d670 v h) b48 (neg2 b28) (neg2 b44) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g0.c13 (neg2 b9) (neg2 b6) (neg2 b10)
  have b3 : v 3 := u3x0 h.g1.c324 b12 b14
  have b47 : v 47 := u3x1 h.g2.c408 b5 b13
  have b32 : ¬ v 32 := u4x3 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b29)
  have b22 : ¬ v 22 := u4x2 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b24)
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b34 : v 34 := u3x1 h.g2.c485 b32 (neg2 b52)
  have b45 : v 45 := u3x2 h.g1.c334 b22 b43
  have b58 : ¬ v 58 := u5x0 (d686 v h) (neg2 b21) (neg2 b47) (neg2 b28) (neg2 b49)
  have b59 : ¬ v 59 := u5x0 (d687 v h) (neg2 b45) (neg2 b34) (neg2 b52) (neg2 b11)
  have b60 : v 60 := u3x2 h.g3.c559 b58 b59
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b30 : v 30 := u2x1 h.g3.c569 (neg2 b60)
  exact u4x4 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d689 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 48 ∨ ¬ v 30 ∨ ¬ v 52 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x3 h.g0.c19 (neg2 b9) (neg2 b11) (neg2 b10)
  have b34 : ¬ v 34 := u4x3 h.g0.c73 (neg2 b2) (neg2 b11) (neg2 b30)
  have b8 : v 8 := u3x0 h.g2.c466 b12 b50
  have b6 : v 6 := u3x0 h.g2.c421 b12 b48
  have b31 : v 31 := u3x0 h.g2.c440 b34 (neg2 b52)
  have b32 : v 32 := u3x0 h.g2.c484 b34 b50
  exact u4x4 h.g0.c159 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d690 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 46 ∨ ¬ v 34 ∨ ¬ v 12 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g3.c544 (neg2 b56) (neg2 b46)
  have b29 : v 29 := u3x2 h.g3.c553 (neg2 b56) (neg2 b52)
  exact u4x4 h.g0.c152 (neg2 b3) (neg2 b12) (neg2 b29) (neg2 b34)

theorem d691 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 28 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g3.c549 (neg2 b55) (neg2 b49)
  have b15 : v 15 := u3x2 h.g3.c546 (neg2 b55) (neg2 b47)
  exact u4x4 h.g0.c195 (neg2 b15) (neg2 b21) (neg2 b22) (neg2 b28)

theorem d692 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 26 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b44 : ¬ v 44 := u4x0 (d688 v h) (neg2 b10) b13 (neg2 b9)
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b50 : ¬ v 50 := u4x2 (d676 v h) (neg2 b49) (neg2 b2) (neg2 b9)
  have b28 : v 28 := u3x2 h.g3.c528 b26 (neg2 b49)
  have b67 : ¬ v 67 := u3x0 h.g4.c624 (neg2 b49) b26
  have b52 : v 52 := u3x2 h.g3.c526 b26 (neg2 b49)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b48 : ¬ v 48 := u3x1 h.g4.c622 (neg2 b68) b19
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  have b11 : ¬ v 11 := u8x0 (d689 v h) b48 (neg2 b30) (neg2 b52) b50 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : v 5 := u3x0 h.g2.c414 b11 b13
  have b6 : ¬ v 6 := u4x2 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b10)
  have b31 : ¬ v 31 := u4x3 h.g0.c70 (neg2 b2) (neg2 b5) (neg2 b30)
  have b23 : ¬ v 23 := u4x2 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b24)
  have b47 : v 47 := u3x1 h.g2.c415 b6 b48
  have b12 : v 12 := u3x1 h.g2.c421 b6 b48
  have b34 : v 34 := u3x1 h.g2.c439 b31 b48
  have b46 : v 46 := u3x2 h.g2.c382 b23 (neg2 b49)
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b56 : ¬ v 56 := u5x0 (d690 v h) (neg2 b46) (neg2 b34) (neg2 b12) (neg2 b52)
  have b55 : ¬ v 55 := u5x0 (d691 v h) (neg2 b21) (neg2 b47) (neg2 b28) (neg2 b49)
  have b57 : v 57 := u3x2 h.g3.c541 b55 b56
  have b3 : v 3 := u2x1 h.g3.c542 (neg2 b57)
  have b29 : v 29 := u2x1 h.g3.c551 (neg2 b57)
  exact u4x4 h.g0.c152 (neg2 b3) (neg2 b12) (neg2 b29) (neg2 b34)

theorem d693 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b44 : ¬ v 44 := u4x0 (d688 v h) (neg2 b10) b13 (neg2 b9)
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b49 : ¬ v 49 := u5x0 (d692 v h) b26 (neg2 b10) b13 (neg2 b9)
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b8 : ¬ v 8 := u4x2 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b10)
  have b50 : v 50 := u3x2 h.g2.c460 b8 b49
  have b46 : ¬ v 46 := u3x2 h.g2.c461 b8 b49
  have b11 : ¬ v 11 := u5x1 (d681 v h) b26 (neg2 b50) b19 b13
  have b68 : ¬ v 68 := u3x0 h.g4.c625 (neg2 b50) b26
  have b16 : v 16 := u3x0 h.g1.c370 b44 b46
  have b5 : v 5 := u3x0 h.g2.c414 b11 b13
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16)
  have b47 : ¬ v 47 := u3x1 h.g4.c621 (neg2 b67) b19
  exact u7x7 (d661 v h) (neg2 b50) b47 b46 (neg2 b2) (neg2 b5) b18 (neg2 b9)

theorem d694 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : ¬ v 44 := u4x0 (d688 v h) (neg2 b10) b13 (neg2 b9)
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b26 : v 26 := u4x0 (d693 v h) (neg2 b10) b13 (neg2 b9)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b50 : ¬ v 50 := u3x2 h.g1.c380 b23 b44
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b8 : v 8 := u3x0 h.g2.c460 b49 b50
  exact u4x4 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d695 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 49 ∨ ¬ v 46 ∨ ¬ v 26 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u4x2 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b10)
  have b24 : ¬ v 24 := u4x2 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b26)
  have b63 : ¬ v 63 := u2x0 h.g3.c581 b6
  have b62 : ¬ v 62 := u3x0 h.g3.c583 (neg2 b46) b6
  have b61 : ¬ v 61 := u3x0 h.g3.c585 (neg2 b49) b24
  exact u3x3 h.g3.c577 b61 b62 b63

theorem d696 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b44 : ¬ v 44 := u4x0 (d688 v h) (neg2 b10) b13 (neg2 b9)
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b26 : v 26 := u4x0 (d693 v h) (neg2 b10) b13 (neg2 b9)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b50 : ¬ v 50 := u3x2 h.g1.c380 b23 b44
  have b46 : v 46 := u3x2 h.g1.c379 b23 b44
  have b49 : v 49 := u4x0 (d694 v h) (neg2 b10) b13 (neg2 b9)
  have b5 : ¬ v 5 := u6x0 (d695 v h) (neg2 b49) (neg2 b46) (neg2 b26) (neg2 b10) (neg2 b9)
  have b47 : v 47 := u3x1 h.g2.c408 b5 b13
  have b11 : v 11 := u3x1 h.g2.c414 b5 b13
  have b48 : ¬ v 48 := u3x2 h.g3.c518 b19 (neg2 b47)
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b30 : ¬ v 30 := u8x2 (d689 v h) (neg2 b11) b48 (neg2 b52) b50 (neg2 b2) (neg2 b10) (neg2 b9)
  exact u3x3 h.g2.c389 b30 b44 (neg2 b52)

theorem d697 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 20 ∨ ¬ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u2x1 h.g3.c542 (neg2 b57)
  have b15 : v 15 := u2x1 h.g3.c545 (neg2 b57)
  exact u4x4 h.g0.c110 (neg2 b3) (neg2 b12) (neg2 b15) (neg2 b20)

theorem d698 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 35 ∨ ¬ v 28 ∨ ¬ v 51 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x2 h.g3.c552 (neg2 b55) (neg2 b51)
  have b22 : v 22 := u3x2 h.g3.c549 (neg2 b55) (neg2 b49)
  exact u4x4 h.g1.c258 (neg2 b22) (neg2 b28) (neg2 b29) (neg2 b35)

theorem d699 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 26 ∨ ¬ v 49 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b10 : ¬ v 10 := u3x0 (d696 v h) b13 (neg2 b9)
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b68 : ¬ v 68 := u3x0 h.g4.c619 (neg2 b46) b10
  have b51 : v 51 := u3x1 h.g3.c506 b10 (neg2 b46)
  have b44 : ¬ v 44 := u3x1 h.g3.c509 b10 (neg2 b46)
  have b12 : v 12 := u3x1 h.g3.c512 b10 (neg2 b46)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b47 : ¬ v 47 := u3x1 h.g4.c621 (neg2 b67) b19
  have b50 : ¬ v 50 := u4x2 (d676 v h) (neg2 b49) (neg2 b2) (neg2 b9)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b5 : v 5 := u3x0 h.g2.c408 b47 b13
  have b6 : v 6 := u3x0 h.g2.c416 b47 (neg2 b46)
  have b32 : v 32 := u3x0 h.g2.c481 (neg2 b51) b50
  have b28 : v 28 := u3x2 h.g1.c381 b23 b44
  have b24 : ¬ v 24 := u4x2 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b48 : v 48 := u3x2 h.g2.c424 b24 b47
  have b7 : v 7 := u3x0 h.g2.c459 b11 b13
  have b20 : v 20 := u3x1 h.g3.c521 b19 (neg2 b48)
  have b30 : ¬ v 30 := u4x2 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b32)
  have b35 : v 35 := u3x2 h.g2.c390 b30 b44
  have b57 : ¬ v 57 := u3x0 (d697 v h) (neg2 b20) (neg2 b12)
  have b55 : ¬ v 55 := u5x0 (d698 v h) (neg2 b35) (neg2 b28) (neg2 b51) (neg2 b49)
  have b56 : v 56 := u3x1 h.g3.c541 b55 b57
  have b15 : v 15 := u3x2 h.g3.c547 (neg2 b56) (neg2 b48)
  have b3 : v 3 := u3x2 h.g3.c544 (neg2 b56) (neg2 b46)
  exact u4x4 h.g0.c110 (neg2 b3) (neg2 b12) (neg2 b15) (neg2 b20)

theorem d700 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 14 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x0 h.g2.c463 (neg2 b44) b50
  have b18 : v 18 := u3x0 h.g2.c472 (neg2 b47) b50
  exact u4x4 h.g0.c123 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d702 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c598 (neg2 b65) (neg2 b45)
  have b32 : v 32 := u3x2 h.g4.c607 (neg2 b65) (neg2 b52)
  exact u4x4 h.g0.c80 (neg2 b7) (neg2 b11) (neg2 b32) (neg2 b34)

theorem d703 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 14 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g4.c600 (neg2 b64) (neg2 b44)
  have b18 : v 18 := u3x2 h.g4.c603 (neg2 b64) (neg2 b47)
  exact u4x4 h.g0.c123 (neg2 b8) (neg2 b14) (neg2 b18) (neg2 b21)

theorem d704 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 49 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b10 : ¬ v 10 := u3x0 (d696 v h) b13 (neg2 b9)
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b46 : ¬ v 46 := u5x0 (d699 v h) (neg2 b26) (neg2 b49) b13 (neg2 b9)
  have b23 : v 23 := u3x0 h.g2.c382 (neg2 b49) b46
  have b2 : ¬ v 2 := u4x0 h.g0.c51 (neg2 b9) (neg2 b23) (neg2 b26)
  have b44 : v 44 := u3x1 h.g1.c363 b2 b13
  have b43 : ¬ v 43 := u3x1 h.g1.c366 b2 b13
  have b11 : v 11 := u3x1 h.g1.c369 b2 b13
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b67 : ¬ v 67 := u3x0 h.g4.c618 (neg2 b44) b10
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b48 : ¬ v 48 := u3x1 h.g4.c622 (neg2 b68) b19
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  have b28 : ¬ v 28 := u5x1 (d670 v h) b48 (neg2 b14) (neg2 b44) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g0.c55 (neg2 b9) (neg2 b24) (neg2 b26)
  have b22 : v 22 := u3x0 h.g1.c339 (neg2 b49) b28
  have b47 : v 47 := u3x1 h.g2.c408 b5 b13
  have b3 : ¬ v 3 := u4x0 h.g0.c128 (neg2 b6) (neg2 b22) (neg2 b24)
  have b31 : ¬ v 31 := u4x3 h.g1.c254 (neg2 b22) (neg2 b24) (neg2 b29)
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b45 : v 45 := u3x2 h.g1.c316 b3 b43
  have b34 : v 34 := u3x1 h.g2.c439 b31 b48
  have b65 : ¬ v 65 := u5x0 (d702 v h) (neg2 b34) (neg2 b45) (neg2 b52) (neg2 b11)
  have b64 : ¬ v 64 := u5x0 (d703 v h) (neg2 b21) (neg2 b47) (neg2 b14) (neg2 b44)
  have b66 : v 66 := u3x2 h.g3.c595 b64 b65
  have b7 : v 7 := u2x1 h.g3.c596 (neg2 b66)
  have b32 : v 32 := u2x1 h.g4.c605 (neg2 b66)
  exact u4x4 h.g0.c80 (neg2 b7) (neg2 b11) (neg2 b32) (neg2 b34)

theorem d705 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 48 ∨ ¬ v 28 ∨ ¬ v 49 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  exact u5x5 (d670 v h) b48 (neg2 b28) (neg2 b14) (neg2 b44) (neg2 b49)

theorem d706 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b10 : ¬ v 10 := u3x0 (d696 v h) b13 (neg2 b9)
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b26 : ¬ v 26 := u4x0 (d704 v h) (neg2 b49) b13 (neg2 b9)
  have b28 : v 28 := u3x2 h.g3.c528 b26 (neg2 b49)
  have b67 : ¬ v 67 := u3x0 h.g4.c624 (neg2 b49) b26
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b46 : ¬ v 46 := u3x1 h.g4.c619 (neg2 b68) b10
  have b48 : ¬ v 48 := u3x1 h.g4.c622 (neg2 b68) b19
  have b23 : v 23 := u3x0 h.g2.c382 (neg2 b49) b46
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  have b44 : ¬ v 44 := u5x0 (d705 v h) b48 (neg2 b28) (neg2 b49) b10
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b16 : v 16 := u3x0 h.g1.c370 b44 b46
  have b5 : ¬ v 5 := u4x1 h.g0.c49 (neg2 b2) (neg2 b23) (neg2 b24)
  have b21 : ¬ v 21 := u4x1 h.g0.c200 (neg2 b16) (neg2 b23) (neg2 b28)
  have b47 : v 47 := u3x1 h.g2.c408 b5 b13
  exact u3x3 h.g3.c519 b19 (neg2 b47) b21

theorem d707 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 26 ∨ ¬ v 2 ∨ v 44 ∨ ¬ v 7 ∨ v 49 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u3x1 h.g4.c619 (neg2 b68) b10
  have b50 : ¬ v 50 := u3x1 h.g4.c625 (neg2 b68) b26
  have b16 : v 16 := u3x0 h.g1.c370 b44 b46
  have b18 : v 18 := u3x0 h.g2.c469 b49 b50
  exact u4x4 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16) (neg2 b18)

theorem d708 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 28 ∨ v 48 ∨ v 49 ∨ v 19 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b51 : v 51 := u2x1 h.g4.c629 (neg2 b67)
  have b47 : ¬ v 47 := u3x1 h.g4.c621 (neg2 b67) b19
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b5 : v 5 := u3x0 h.g2.c408 b47 b13
  have b24 : v 24 := u3x0 h.g2.c424 b47 b48
  have b32 : ¬ v 32 := u4x3 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b31)
  have b35 : ¬ v 35 := u4x3 h.g1.c267 (neg2 b24) (neg2 b28) (neg2 b31)
  exact u3x3 h.g2.c480 b32 b49 b35

theorem d709 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 44 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b49 : ¬ v 49 := u3x0 (d706 v h) b13 (neg2 b9)
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b10 : ¬ v 10 := u3x0 (d696 v h) b13 (neg2 b9)
  have b46 : ¬ v 46 := u3x1 h.g4.c619 (neg2 b68) b10
  have b26 : v 26 := u7x1 (d707 v h) (neg2 b68) (neg2 b2) b44 (neg2 b7) b49 b10
  have b23 : v 23 := u3x0 h.g1.c379 b44 b46
  exact u4x4 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b23) (neg2 b26)

theorem d710 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 67 ∨ v 44 ∨ v 49 ∨ v 19 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : ¬ v 47 := u3x1 h.g4.c621 (neg2 b67) b19
  have b5 : v 5 := u3x0 h.g2.c408 b47 b13
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b28 : ¬ v 28 := u6x1 (d708 v h) (neg2 b67) b48 b49 b19 b13
  have b24 : v 24 := u3x0 h.g2.c424 b47 b48
  have b23 : v 23 := u3x0 h.g1.c381 b44 b28
  exact u4x4 h.g0.c49 (neg2 b2) (neg2 b5) (neg2 b23) (neg2 b24)

theorem d711 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b49 : ¬ v 49 := u3x0 (d706 v h) b13 (neg2 b9)
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b2 : v 2 := u3x0 h.g1.c363 b44 b13
  have b68 : ¬ v 68 := u4x0 (d709 v h) b44 b13 (neg2 b9)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b48 : v 48 := u6x0 (d710 v h) (neg2 b67) b44 b49 b19 b13
  have b18 : v 18 := u3x0 h.g2.c470 b49 (neg2 b48)
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  exact u4x4 h.g0.c29 (neg2 b2) (neg2 b7) (neg2 b16) (neg2 b18)

theorem d712 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 27 ∨ ¬ v 50 ∨ ¬ v 34 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x2 h.g3.c550 (neg2 b56) (neg2 b50)
  have b29 : v 29 := u3x2 h.g3.c553 (neg2 b56) (neg2 b52)
  exact u4x4 h.g1.c257 (neg2 b22) (neg2 b27) (neg2 b29) (neg2 b34)

theorem d713 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 47 ∨ ¬ v 21 ∨ ¬ v 14 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x2 h.g3.c543 (neg2 b55) (neg2 b44)
  have b15 : v 15 := u3x2 h.g3.c546 (neg2 b55) (neg2 b47)
  exact u4x4 h.g0.c111 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d714 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b44 : v 44 := u3x0 (d711 v h) b13 (neg2 b9)
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b10 : ¬ v 10 := u3x0 (d696 v h) b13 (neg2 b9)
  have b67 : ¬ v 67 := u3x0 h.g4.c618 (neg2 b44) b10
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b48 : ¬ v 48 := u3x1 h.g4.c622 (neg2 b68) b19
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b49 : ¬ v 49 := u3x0 (d706 v h) b13 (neg2 b9)
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b32 : v 32 := u3x0 h.g2.c479 b49 (neg2 b52)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b46 : ¬ v 46 := u3x2 h.g3.c509 b10 (neg2 b44)
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b30 : ¬ v 30 := u4x2 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b32)
  have b51 : ¬ v 51 := u3x1 h.g2.c391 b30 b46
  have b34 : v 34 := u3x1 h.g2.c395 b30 (neg2 b52)
  have b21 : v 21 := u3x2 h.g3.c516 b19 b51
  have b11 : ¬ v 11 := u4x1 h.g0.c80 (neg2 b7) (neg2 b32) (neg2 b34)
  have b5 : v 5 := u3x0 h.g2.c414 b11 b13
  have b31 : ¬ v 31 := u4x2 h.g0.c75 (neg2 b5) (neg2 b7) (neg2 b32)
  have b8 : ¬ v 8 := u4x3 h.g0.c12 (neg2 b5) (neg2 b7) (neg2 b6)
  have b47 : v 47 := u3x1 h.g2.c433 b31 b48
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b26 : v 26 := u3x0 h.g3.c524 b51 (neg2 b50)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b27 : v 27 := u3x1 h.g2.c385 b23 b46
  have b56 : ¬ v 56 := u5x0 (d712 v h) (neg2 b27) (neg2 b50) (neg2 b34) (neg2 b52)
  have b55 : ¬ v 55 := u5x0 (d713 v h) (neg2 b47) (neg2 b21) (neg2 b14) (neg2 b44)
  have b57 : v 57 := u3x2 h.g3.c541 b55 b56
  have b3 : v 3 := u2x1 h.g3.c542 (neg2 b57)
  have b15 : v 15 := u2x1 h.g3.c545 (neg2 b57)
  exact u4x4 h.g0.c111 (neg2 b3) (neg2 b14) (neg2 b15) (neg2 b21)

theorem d715 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b19 : ¬ v 19 := u3x0 (d675 v h) b13 (neg2 b9)
  have b10 : ¬ v 10 := u3x0 (d696 v h) b13 (neg2 b9)
  have b49 : ¬ v 49 := u3x0 (d706 v h) b13 (neg2 b9)
  have b7 : v 7 := u3x0 h.g2.c453 b49 b13
  have b44 : v 44 := u3x0 (d711 v h) b13 (neg2 b9)
  have b46 : ¬ v 46 := u3x2 h.g3.c509 b10 (neg2 b44)
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b67 : ¬ v 67 := u3x0 h.g4.c618 (neg2 b44) b10
  have b32 : v 32 := u3x0 h.g2.c479 b49 (neg2 b52)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b48 : ¬ v 48 := u3x1 h.g4.c622 (neg2 b68) b19
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b2 : ¬ v 2 := u3x0 (d714 v h) b13 (neg2 b9)
  have b43 : ¬ v 43 := u3x1 h.g1.c366 b2 b13
  have b11 : v 11 := u3x1 h.g1.c369 b2 b13
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b34 : ¬ v 34 := u4x3 h.g0.c80 (neg2 b7) (neg2 b11) (neg2 b32)
  have b30 : v 30 := u3x0 h.g2.c394 b34 b46
  have b31 : v 31 := u3x0 h.g2.c439 b34 b48
  have b8 : ¬ v 8 := u4x1 h.g0.c159 (neg2 b6) (neg2 b31) (neg2 b32)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b26 : v 26 := u5x0 (d681 v h) (neg2 b11) (neg2 b50) b19 b13
  have b22 : v 22 := u3x0 h.g1.c335 b43 (neg2 b50)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b9) (neg2 b11) (neg2 b26)
  have b23 : ¬ v 23 := u4x1 h.g1.c253 (neg2 b22) (neg2 b29) (neg2 b30)
  exact u3x3 h.g2.c386 b23 b27 (neg2 b50)

theorem d716 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 50 ∨ ¬ v 27 ∨ v 48 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b10 : ¬ v 10 := u4x2 h.g0.c20 (neg2 b9) (neg2 b13) (neg2 b14)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b13) (neg2 b6) (neg2 b14)
  have b67 : ¬ v 67 := u3x0 h.g4.c618 (neg2 b44) b10
  have b11 : v 11 := u3x1 h.g2.c412 b5 b48
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b26 : ¬ v 26 := u4x2 h.g0.c61 (neg2 b9) (neg2 b11) (neg2 b27)
  exact u3x3 h.g4.c625 (neg2 b68) (neg2 b50) b26

theorem d717 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 49 ∨ ¬ v 31 ∨ v 48 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b10 : v 10 := u3x0 h.g3.c510 (neg2 b44) b14
  have b3 : v 3 := u3x0 h.g1.c321 (neg2 b44) b14
  have b8 : v 8 := u3x0 h.g2.c465 (neg2 b44) b14
  have b5 : ¬ v 5 := u4x0 h.g0.c13 (neg2 b9) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x2 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b31)
  have b7 : ¬ v 7 := u4x0 h.g0.c16 (neg2 b9) (neg2 b8) (neg2 b10)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b45 : v 45 := u3x2 h.g1.c343 b29 b43
  exact u3x3 h.g2.c452 b7 b49 (neg2 b45)

theorem d718 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 23 ∨ ¬ v 31 ∨ v 48 ∨ v 19 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b49 : ¬ v 49 := u3x1 h.g2.c382 b23 b46
  have b27 : v 27 := u3x1 h.g2.c385 b23 b46
  have b14 : v 14 := u6x0 (d717 v h) b49 (neg2 b31) b48 (neg2 b44) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b13) (neg2 b6) (neg2 b14)
  have b50 : ¬ v 50 := u6x1 (d716 v h) (neg2 b14) (neg2 b27) b48 (neg2 b44) (neg2 b9)
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  exact u5x5 (d700 v h) b50 (neg2 b21) (neg2 b47) (neg2 b14) (neg2 b44)

theorem d719 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 31 ∨ v 48 ∨ v 19 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b10 : v 10 := u3x0 h.g3.c509 (neg2 b44) (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  have b5 : ¬ v 5 := u4x0 h.g0.c13 (neg2 b9) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x2 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b31)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b52 : ¬ v 52 := u3x2 h.g1.c344 b29 b43
  exact u3x3 h.g3.c517 b19 (neg2 b47) b52

theorem d720 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 23 ∨ v 46 ∨ ¬ v 31 ∨ v 48 ∨ v 19 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b55 : ¬ v 55 := u2x0 h.g3.c557 b43
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b16 : v 16 := u3x0 h.g1.c373 (neg2 b47) b46
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b28 : ¬ v 28 := u4x3 h.g0.c200 (neg2 b16) (neg2 b21) (neg2 b23)
  have b3 : ¬ v 3 := u4x0 h.g0.c149 (neg2 b6) (neg2 b29) (neg2 b31)
  have b22 : v 22 := u3x0 h.g1.c336 b43 b28
  have b57 : ¬ v 57 := u2x0 h.g3.c542 b3
  have b14 : v 14 := u3x2 h.g1.c318 b3 b43
  have b24 : ¬ v 24 := u4x1 h.g1.c254 (neg2 b22) (neg2 b29) (neg2 b31)
  have b30 : ¬ v 30 := u4x3 h.g1.c253 (neg2 b22) (neg2 b23) (neg2 b29)
  have b56 : v 56 := u3x1 h.g3.c541 b55 b57
  have b50 : v 50 := u5x0 (d700 v h) (neg2 b21) (neg2 b47) (neg2 b14) (neg2 b44)
  have b27 : v 27 := u3x1 h.g2.c430 b24 b48
  have b34 : v 34 := u3x1 h.g2.c395 b30 (neg2 b52)
  exact u5x5 (d712 v h) (neg2 b56) (neg2 b27) (neg2 b50) (neg2 b34) (neg2 b52)

theorem d721 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b10 : ¬ v 10 := u4x3 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6)
  exact u3x3 h.g3.c510 b10 (neg2 b44) b14

theorem d722 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 23 ∨ v 48 ∨ v 19 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b5 : ¬ v 5 := u4x0 (d721 v h) (neg2 b6) (neg2 b44) (neg2 b9)
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b11 : v 11 := u3x1 h.g2.c412 b5 b48
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b31 : ¬ v 31 := u7x3 (d720 v h) b5 (neg2 b23) b46 b48 b19 (neg2 b44)
  have b16 : v 16 := u3x0 h.g1.c373 (neg2 b47) b46
  have b51 : ¬ v 51 := u3x1 h.g2.c436 b31 b48
  have b34 : v 34 := u3x1 h.g2.c439 b31 b48
  have b28 : ¬ v 28 := u4x3 h.g0.c200 (neg2 b16) (neg2 b21) (neg2 b23)
  have b26 : v 26 := u3x0 h.g3.c525 b51 b28
  have b22 : v 22 := u3x0 h.g1.c336 b43 b28
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b9) (neg2 b11) (neg2 b26)
  have b15 : ¬ v 15 := u4x0 h.g0.c190 (neg2 b16) (neg2 b22) (neg2 b23)
  have b24 : v 24 := u3x0 h.g2.c430 b27 b48
  have b45 : v 45 := u3x2 h.g1.c325 b15 b43
  have b10 : ¬ v 10 := u4x1 h.g0.c139 (neg2 b6) (neg2 b24) (neg2 b26)
  have b65 : ¬ v 65 := u5x0 (d702 v h) (neg2 b34) (neg2 b45) (neg2 b52) (neg2 b11)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b64 : ¬ v 64 := u5x0 (d703 v h) (neg2 b21) (neg2 b47) (neg2 b14) (neg2 b44)
  have b66 : v 66 := u3x2 h.g3.c595 b64 b65
  have b7 : v 7 := u2x1 h.g3.c596 (neg2 b66)
  have b8 : v 8 := u2x1 h.g4.c599 (neg2 b66)
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d723 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 48 ∨ v 19 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b5 : ¬ v 5 := u4x0 (d721 v h) (neg2 b6) (neg2 b44) (neg2 b9)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b11 : v 11 := u3x1 h.g2.c412 b5 b48
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b46 : v 46 := u6x0 (d722 v h) (neg2 b23) b48 b19 (neg2 b44) (neg2 b9)
  have b10 : v 10 := u3x0 h.g3.c509 (neg2 b44) (neg2 b46)
  have b8 : v 8 := u3x0 h.g2.c464 (neg2 b44) (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  have b31 : ¬ v 31 := u6x1 (d719 v h) (neg2 b46) b48 b19 (neg2 b44) (neg2 b9)
  have b32 : ¬ v 32 := u4x3 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b29)
  have b34 : v 34 := u3x1 h.g2.c439 b31 b48
  have b49 : v 49 := u3x1 h.g2.c479 b32 (neg2 b52)
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  have b26 : ¬ v 26 := u5x1 (d684 v h) b48 (neg2 b49) (neg2 b44) (neg2 b10)
  have b22 : ¬ v 22 := u4x2 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b24)
  have b28 : v 28 := u3x2 h.g3.c528 b26 (neg2 b49)
  have b45 : v 45 := u3x2 h.g1.c337 b22 (neg2 b49)
  have b2 : ¬ v 2 := u4x0 h.g0.c53 (neg2 b13) (neg2 b23) (neg2 b28)
  have b58 : ¬ v 58 := u5x0 (d686 v h) (neg2 b21) (neg2 b47) (neg2 b28) (neg2 b49)
  have b59 : ¬ v 59 := u5x0 (d687 v h) (neg2 b45) (neg2 b34) (neg2 b52) (neg2 b11)
  have b60 : ¬ v 60 := u2x0 h.g3.c560 b2
  exact u3x3 h.g3.c559 b58 b59 b60

theorem d724 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 48 ∨ v 19 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : ¬ v 23 := u5x0 (d723 v h) b48 b19 (neg2 b44) (neg2 b9)
  have b60 : ¬ v 60 := u2x0 h.g3.c566 b23
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b5 : ¬ v 5 := u4x0 (d721 v h) (neg2 b6) (neg2 b44) (neg2 b9)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b11 : v 11 := u3x1 h.g2.c412 b5 b48
  have b8 : v 8 := u3x0 h.g2.c464 (neg2 b44) (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  have b31 : ¬ v 31 := u6x1 (d719 v h) (neg2 b46) b48 b19 (neg2 b44) (neg2 b9)
  have b32 : ¬ v 32 := u4x3 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b29)
  have b34 : v 34 := u3x1 h.g2.c439 b31 b48
  have b49 : v 49 := u3x1 h.g2.c479 b32 (neg2 b52)
  have b24 : v 24 := u3x0 h.g2.c427 (neg2 b49) b48
  have b58 : ¬ v 58 := u3x0 h.g3.c567 (neg2 b49) b23
  have b22 : ¬ v 22 := u4x2 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b24)
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b45 : v 45 := u3x2 h.g1.c337 b22 (neg2 b49)
  exact u5x5 (d687 v h) (neg2 b59) (neg2 b45) (neg2 b34) (neg2 b52) (neg2 b11)

theorem d725 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 19 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b5 : ¬ v 5 := u4x0 (d721 v h) (neg2 b6) (neg2 b44) (neg2 b9)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b11 : v 11 := u3x1 h.g2.c412 b5 b48
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b23 : ¬ v 23 := u5x0 (d723 v h) b48 b19 (neg2 b44) (neg2 b9)
  have b46 : ¬ v 46 := u5x0 (d724 v h) b48 b19 (neg2 b44) (neg2 b9)
  have b31 : ¬ v 31 := u7x2 (d718 v h) b46 b23 b48 b19 (neg2 b44) (neg2 b9)
  have b27 : v 27 := u3x1 h.g2.c385 b23 b46
  have b34 : v 34 := u3x1 h.g2.c439 b31 b48
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b11) (neg2 b13) (neg2 b27)
  have b22 : ¬ v 22 := u4x0 h.g1.c257 (neg2 b27) (neg2 b29) (neg2 b34)
  exact u3x3 h.g1.c336 b22 b43 b28

theorem d726 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 43 ∨ ¬ v 35 ∨ ¬ v 51 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : v 30 := u3x2 h.g3.c570 (neg2 b58) (neg2 b51)
  have b2 : v 2 := u3x2 h.g3.c561 (neg2 b58) (neg2 b43)
  exact u4x4 h.g0.c74 (neg2 b2) (neg2 b13) (neg2 b30) (neg2 b35)

theorem d727 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 27 ∨ ¬ v 50 ∨ ¬ v 20 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b23 : v 23 := u3x2 h.g3.c568 (neg2 b59) (neg2 b50)
  have b16 : v 16 := u3x2 h.g3.c565 (neg2 b59) (neg2 b48)
  exact u4x4 h.g0.c199 (neg2 b16) (neg2 b20) (neg2 b23) (neg2 b27)

theorem d728 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b48 : v 48 := u4x0 (d725 v h) b19 (neg2 b44) (neg2 b9)
  have b51 : v 51 := u3x1 h.g3.c515 b19 (neg2 b48)
  have b47 : ¬ v 47 := u3x1 h.g3.c518 b19 (neg2 b48)
  have b20 : v 20 := u3x1 h.g3.c521 b19 (neg2 b48)
  have b68 : ¬ v 68 := u3x0 h.g4.c622 (neg2 b48) b19
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b10 : v 10 := u3x2 h.g4.c618 (neg2 b67) (neg2 b44)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b9) (neg2 b13) (neg2 b10)
  have b3 : v 3 := u3x0 h.g1.c321 (neg2 b44) b14
  have b6 : v 6 := u3x0 h.g2.c420 (neg2 b44) b14
  have b8 : v 8 := u3x0 h.g2.c465 (neg2 b44) b14
  have b5 : ¬ v 5 := u4x0 (d721 v h) (neg2 b6) (neg2 b44) (neg2 b9)
  have b45 : ¬ v 45 := u3x2 h.g2.c407 b5 b47
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b31 : ¬ v 31 := u4x3 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b29)
  have b52 : ¬ v 52 := u3x2 h.g2.c434 b31 b47
  have b35 : v 35 := u3x2 h.g2.c435 b31 b47
  have b50 : v 50 := u3x2 h.g2.c481 b32 (neg2 b51)
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  have b26 : ¬ v 26 := u4x3 h.g0.c139 (neg2 b6) (neg2 b10) (neg2 b24)
  have b22 : ¬ v 22 := u4x2 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b24)
  have b27 : v 27 := u3x1 h.g3.c529 b26 b52
  have b43 : v 43 := u3x1 h.g1.c335 b22 (neg2 b50)
  have b58 : ¬ v 58 := u5x0 (d726 v h) (neg2 b43) (neg2 b35) (neg2 b51) (neg2 b13)
  have b59 : ¬ v 59 := u5x0 (d727 v h) (neg2 b27) (neg2 b50) (neg2 b20) (neg2 b48)
  have b60 : v 60 := u3x2 h.g3.c559 b58 b59
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b30 : v 30 := u2x1 h.g3.c569 (neg2 b60)
  exact u4x4 h.g0.c74 (neg2 b2) (neg2 b13) (neg2 b30) (neg2 b35)

theorem d729 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b16 : v 16 := u2x1 h.g3.c563 (neg2 b60)
  exact u4x4 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b16) (neg2 b19)

theorem d730 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 58 ∨ ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b19 : v 19 := u3x0 (d728 v h) (neg2 b44) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c40 (neg2 b9) (neg2 b19) (neg2 b20)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b47 : ¬ v 47 := u3x1 h.g1.c375 b16 b21
  have b30 : v 30 := u3x2 h.g3.c570 (neg2 b58) (neg2 b51)
  have b35 : ¬ v 35 := u4x3 h.g0.c74 (neg2 b2) (neg2 b13) (neg2 b30)
  have b31 : v 31 := u3x0 h.g2.c438 (neg2 b51) b35
  have b32 : v 32 := u3x0 h.g2.c483 (neg2 b51) b35
  have b29 : v 29 := u3x0 h.g1.c348 (neg2 b51) b35
  have b5 : ¬ v 5 := u4x1 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b31)
  have b7 : ¬ v 7 := u4x1 h.g0.c71 (neg2 b2) (neg2 b30) (neg2 b32)
  have b45 : ¬ v 45 := u3x2 h.g2.c407 b5 b47
  have b50 : v 50 := u3x2 h.g2.c457 b7 b11
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  have b6 : ¬ v 6 := u4x1 h.g0.c149 (neg2 b3) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x0 h.g1.c259 (neg2 b24) (neg2 b30) (neg2 b31)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b27 : v 27 := u3x1 h.g2.c386 b23 (neg2 b50)
  have b10 : ¬ v 10 := u4x2 h.g0.c20 (neg2 b9) (neg2 b13) (neg2 b14)
  have b26 : ¬ v 26 := u4x2 h.g0.c208 (neg2 b19) (neg2 b20) (neg2 b27)
  have b67 : ¬ v 67 := u3x0 h.g4.c618 (neg2 b44) b10
  have b68 : ¬ v 68 := u3x0 h.g4.c625 (neg2 b50) b26
  exact u3x3 h.g4.c613 b67 b68 b69

theorem d731 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 51 ∨ ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : v 26 := u3x0 h.g3.c524 b51 (neg2 b50)
  have b23 : ¬ v 23 := u4x2 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c208 (neg2 b19) (neg2 b20) (neg2 b26)
  exact u3x3 h.g2.c386 b23 b27 (neg2 b50)

theorem d732 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 48 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u3x0 (d728 v h) (neg2 b44) (neg2 b9)
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b16 : ¬ v 16 := u4x2 h.g0.c30 (neg2 b2) (neg2 b9) (neg2 b19)
  have b20 : v 20 := u3x1 h.g1.c377 b16 (neg2 b48)
  have b59 : ¬ v 59 := u3x0 h.g3.c565 (neg2 b48) b16
  have b11 : ¬ v 11 := u4x1 h.g0.c40 (neg2 b9) (neg2 b19) (neg2 b20)
  have b58 : v 58 := u3x0 h.g3.c559 b59 b60
  have b51 : ¬ v 51 := u6x0 (d730 v h) (neg2 b58) (neg2 b20) (neg2 b2) (neg2 b44) (neg2 b9)
  have b50 : ¬ v 50 := u6x0 (d731 v h) b51 (neg2 b20) (neg2 b2) (neg2 b19) (neg2 b9)
  have b8 : v 8 := u3x0 h.g2.c463 (neg2 b44) b50
  have b7 : v 7 := u3x0 h.g2.c457 b11 b50
  have b14 : ¬ v 14 := u4x3 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8)
  have b10 : ¬ v 10 := u4x3 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8)
  exact u3x3 h.g3.c510 b10 (neg2 b44) b14

theorem d733 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 48 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u4x0 (d732 v h) (neg2 b48) (neg2 b44) (neg2 b9)
  have b19 : v 19 := u3x0 (d728 v h) (neg2 b44) (neg2 b9)
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b20 : v 20 := u3x1 h.g1.c377 b16 (neg2 b48)
  have b59 : ¬ v 59 := u3x0 h.g3.c565 (neg2 b48) b16
  have b11 : ¬ v 11 := u4x1 h.g0.c40 (neg2 b9) (neg2 b19) (neg2 b20)
  have b58 : v 58 := u3x0 h.g3.c559 b59 b60
  have b46 : v 46 := u3x2 h.g1.c367 b2 b11
  have b43 : ¬ v 43 := u3x1 h.g3.c561 (neg2 b58) b2
  have b10 : v 10 := u3x0 h.g3.c509 (neg2 b44) (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d734 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b10 : v 10 := u3x0 h.g3.c509 (neg2 b44) (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c320 (neg2 b44) (neg2 b46)
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d735 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : v 19 := u3x0 (d728 v h) (neg2 b44) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b9) (neg2 b13) (neg2 b10)
  have b3 : ¬ v 3 := u4x0 h.g0.c109 (neg2 b10) (neg2 b15) (neg2 b19)
  exact u3x3 h.g1.c321 b3 (neg2 b44) b14

theorem d736 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 48 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b16 : v 16 := u4x0 (d733 v h) (neg2 b48) (neg2 b44) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 (d732 v h) (neg2 b48) (neg2 b44) (neg2 b9)
  have b19 : v 19 := u3x0 (d728 v h) (neg2 b44) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b46 : ¬ v 46 := u4x0 (d734 v h) (neg2 b15) (neg2 b19) (neg2 b44)
  have b11 : v 11 := u3x1 h.g1.c367 b2 b46
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b9) (neg2 b11) (neg2 b19)
  have b26 : ¬ v 26 := u6x0 (d659 v h) (neg2 b11) (neg2 b16) b46 (neg2 b19) (neg2 b9)
  have b18 : v 18 := u3x0 h.g2.c476 b20 (neg2 b48)
  have b10 : ¬ v 10 := u4x0 (d735 v h) (neg2 b15) (neg2 b44) (neg2 b9)
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b67 : ¬ v 67 := u3x0 h.g4.c618 (neg2 b44) b10
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b30 : ¬ v 30 := u4x3 h.g1.c211 (neg2 b15) (neg2 b16) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g1.c213 (neg2 b15) (neg2 b18) (neg2 b29)
  have b50 : ¬ v 50 := u3x1 h.g4.c625 (neg2 b68) b26
  have b51 : ¬ v 51 := u3x1 h.g2.c391 b30 b46
  have b34 : v 34 := u3x1 h.g2.c395 b30 (neg2 b52)
  have b49 : v 49 := u3x1 h.g2.c479 b32 (neg2 b52)
  have b8 : v 8 := u3x0 h.g2.c463 (neg2 b44) b50
  have b28 : v 28 := u3x2 h.g3.c525 b26 b51
  have b3 : ¬ v 3 := u4x0 h.g0.c108 (neg2 b8) (neg2 b15) (neg2 b18)
  have b61 : ¬ v 61 := u5x0 (d672 v h) (neg2 b28) (neg2 b14) (neg2 b44) (neg2 b49)
  have b45 : v 45 := u3x2 h.g1.c319 b3 (neg2 b44)
  have b62 : ¬ v 62 := u5x0 (d671 v h) (neg2 b34) (neg2 b45) (neg2 b52) (neg2 b11)
  have b63 : v 63 := u3x2 h.g3.c577 b61 b62
  have b5 : v 5 := u2x1 h.g3.c578 (neg2 b63)
  have b6 : v 6 := u2x1 h.g3.c581 (neg2 b63)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d737 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b19 : v 19 := u3x0 (d728 v h) (neg2 b44) (neg2 b9)
  have b2 : ¬ v 2 := u4x0 (d732 v h) (neg2 b48) (neg2 b44) (neg2 b9)
  have b43 : v 43 := u4x0 (d736 v h) (neg2 b48) (neg2 b44) (neg2 b9)
  have b46 : v 46 := u3x2 h.g1.c364 b2 (neg2 b43)
  have b10 : v 10 := u3x0 h.g3.c509 (neg2 b44) (neg2 b46)
  have b8 : v 8 := u3x0 h.g2.c464 (neg2 b44) (neg2 b46)
  have b7 : ¬ v 7 := u4x0 h.g0.c16 (neg2 b9) (neg2 b8) (neg2 b10)
  have b18 : ¬ v 18 := u4x2 h.g0.c121 (neg2 b8) (neg2 b10) (neg2 b19)
  have b66 : ¬ v 66 := u2x0 h.g3.c596 b7
  have b64 : ¬ v 64 := u3x0 h.g3.c597 (neg2 b43) b7
  have b65 : ¬ v 65 := u3x0 h.g4.c604 (neg2 b48) b18
  exact u3x3 h.g3.c595 b64 b65 b66

theorem d738 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b19 : v 19 := u3x0 (d728 v h) (neg2 b44) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b48 : ¬ v 48 := u3x0 (d737 v h) (neg2 b44) (neg2 b9)
  have b6 : v 6 := u3x0 h.g2.c418 (neg2 b44) b48
  have b5 : ¬ v 5 := u4x0 (d721 v h) (neg2 b6) (neg2 b44) (neg2 b9)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b47 : v 47 := u3x1 h.g2.c406 b5 b48
  have b11 : v 11 := u3x1 h.g2.c412 b5 b48
  have b15 : v 15 := u3x0 h.g1.c327 b43 b21
  have b16 : v 16 := u3x0 h.g1.c375 (neg2 b47) b21
  have b18 : v 18 := u3x0 h.g2.c474 (neg2 b47) b21
  have b46 : ¬ v 46 := u4x0 (d734 v h) (neg2 b15) (neg2 b19) (neg2 b44)
  have b10 : ¬ v 10 := u4x0 (d735 v h) (neg2 b15) (neg2 b44) (neg2 b9)
  have b26 : ¬ v 26 := u6x0 (d659 v h) (neg2 b11) (neg2 b16) b46 (neg2 b19) (neg2 b9)
  have b52 : v 52 := u3x2 h.g3.c508 b10 (neg2 b44)
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b30 : ¬ v 30 := u4x3 h.g1.c211 (neg2 b15) (neg2 b16) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g1.c213 (neg2 b15) (neg2 b18) (neg2 b29)
  have b51 : ¬ v 51 := u3x1 h.g2.c391 b30 b46
  have b49 : v 49 := u3x1 h.g2.c479 b32 (neg2 b52)
  have b28 : v 28 := u3x2 h.g3.c525 b26 b51
  exact u5x5 (d705 v h) (neg2 b44) b48 (neg2 b28) (neg2 b49) b10

theorem d739 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 12 ∨ v 48 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u3x0 h.g1.c334 b43 b45
  have b3 : v 3 := u3x0 h.g1.c316 b43 b45
  have b24 : ¬ v 24 := u4x1 h.g1.c254 (neg2 b22) (neg2 b29) (neg2 b31)
  have b27 : ¬ v 27 := u4x3 h.g0.c131 (neg2 b3) (neg2 b12) (neg2 b22)
  exact u3x3 h.g2.c430 b24 b27 b48

theorem d740 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 48 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b58 : ¬ v 58 := u2x0 h.g3.c575 b44
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b46 : v 46 := u2x1 h.g3.c576 (neg2 b59)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b16 : v 16 := u3x0 h.g1.c372 b44 b21
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b45 : ¬ v 45 := u3x1 h.g3.c562 (neg2 b59) b2
  have b68 : ¬ v 68 := u3x0 h.g4.c619 (neg2 b46) b10
  have b51 : v 51 := u3x1 h.g3.c506 b10 (neg2 b46)
  have b12 : v 12 := u3x1 h.g3.c512 b10 (neg2 b46)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b43 : v 43 := u6x0 (d739 v h) (neg2 b29) (neg2 b31) (neg2 b12) b48 b45
  have b5 : v 5 := u3x0 h.g2.c409 (neg2 b43) b48
  have b35 : ¬ v 35 := u4x3 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b31)
  have b30 : v 30 := u3x0 h.g2.c390 b44 b35
  have b32 : v 32 := u3x0 h.g2.c483 (neg2 b51) b35
  have b15 : ¬ v 15 := u4x0 h.g1.c211 (neg2 b16) (neg2 b29) (neg2 b30)
  have b18 : ¬ v 18 := u4x1 h.g1.c218 (neg2 b16) (neg2 b30) (neg2 b32)
  have b47 : ¬ v 47 := u3x1 h.g1.c328 b15 b45
  have b49 : v 49 := u3x1 h.g2.c471 b18 b21
  have b24 : v 24 := u3x0 h.g2.c424 b47 b48
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  exact u4x4 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b24) (neg2 b26)

theorem d741 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 48 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b10 : v 10 := u4x0 (d740 v h) b48 (neg2 b19) (neg2 b9)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b58 : ¬ v 58 := u2x0 h.g3.c575 b44
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b46 : v 46 := u2x1 h.g3.c576 (neg2 b59)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b5 : v 5 := u3x0 h.g2.c409 (neg2 b43) b48
  have b6 : ¬ v 6 := u4x2 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b10)
  have b47 : v 47 := u3x1 h.g2.c416 b6 (neg2 b46)
  have b18 : v 18 := u3x0 h.g2.c474 (neg2 b47) b21
  have b7 : ¬ v 7 := u4x0 h.g0.c37 (neg2 b9) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u4x0 h.g0.c121 (neg2 b10) (neg2 b18) (neg2 b19)
  have b66 : ¬ v 66 := u2x0 h.g3.c596 b7
  have b64 : ¬ v 64 := u3x0 h.g3.c597 (neg2 b43) b7
  have b65 : ¬ v 65 := u3x0 h.g4.c601 (neg2 b46) b8
  exact u3x3 h.g3.c595 b64 b65 b66

theorem d742 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b16 : v 16 := u3x0 h.g1.c372 b44 b21
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b58 : ¬ v 58 := u2x0 h.g3.c575 b44
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b45 : ¬ v 45 := u3x1 h.g3.c562 (neg2 b59) b2
  have b10 : v 10 := u4x0 (d740 v h) b48 (neg2 b19) (neg2 b9)
  have b43 : ¬ v 43 := u4x0 (d741 v h) b48 (neg2 b19) (neg2 b9)
  have b15 : v 15 := u3x0 h.g1.c327 b43 b21
  have b3 : v 3 := u3x0 h.g1.c316 b43 b45
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d743 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 10 ∨ ¬ v 48 ∨ v 45 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b3 : v 3 := u3x0 h.g1.c316 b43 b45
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d744 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b16 : v 16 := u3x0 h.g1.c372 b44 b21
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b58 : ¬ v 58 := u2x0 h.g3.c575 b44
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b45 : ¬ v 45 := u3x1 h.g3.c562 (neg2 b59) b2
  have b48 : v 48 := u3x0 (d742 v h) (neg2 b19) (neg2 b9)
  have b43 : v 43 := u5x0 (d743 v h) (neg2 b10) (neg2 b48) b45 (neg2 b19)
  have b46 : v 46 := u2x1 h.g3.c576 (neg2 b59)
  have b7 : ¬ v 7 := u4x0 h.g0.c37 (neg2 b9) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u4x0 h.g0.c121 (neg2 b10) (neg2 b18) (neg2 b19)
  have b66 : ¬ v 66 := u2x0 h.g3.c596 b7
  have b64 : ¬ v 64 := u3x0 h.g3.c597 (neg2 b43) b7
  have b65 : ¬ v 65 := u3x0 h.g4.c601 (neg2 b46) b8
  exact u3x3 h.g3.c595 b64 b65 b66

theorem d745 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b48 : v 48 := u3x0 (d742 v h) (neg2 b19) (neg2 b9)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b16 : v 16 := u3x0 h.g1.c372 b44 b21
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b58 : ¬ v 58 := u2x0 h.g3.c575 b44
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b45 : ¬ v 45 := u3x1 h.g3.c562 (neg2 b59) b2
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b9) (neg2 b13) (neg2 b10)
  have b43 : v 43 := u5x0 (d743 v h) (neg2 b10) (neg2 b48) b45 (neg2 b19)
  have b18 : ¬ v 18 := u4x0 (d744 v h) (neg2 b10) (neg2 b19) (neg2 b9)
  have b66 : ¬ v 66 := u2x0 h.g4.c602 b18
  have b20 : v 20 := u3x1 h.g2.c477 b18 b21
  have b65 : ¬ v 65 := u3x0 h.g4.c604 (neg2 b48) b18
  have b12 : ¬ v 12 := u4x1 h.g0.c124 (neg2 b10) (neg2 b19) (neg2 b20)
  have b64 : v 64 := u3x0 h.g3.c595 b65 b66
  have b8 : v 8 := u3x0 h.g2.c468 b12 b14
  have b7 : v 7 := u3x2 h.g3.c597 (neg2 b64) (neg2 b43)
  exact u4x4 h.g0.c16 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d746 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b16 : v 16 := u3x0 h.g1.c372 b44 b21
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b9) (neg2 b13) (neg2 b26)
  have b23 : ¬ v 23 := u4x2 h.g0.c198 (neg2 b16) (neg2 b19) (neg2 b26)
  exact u3x3 h.g1.c381 b23 b44 b28

theorem d747 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 27 ∨ ¬ v 50 ∨ ¬ v 12 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x2 h.g3.c583 (neg2 b62) (neg2 b46)
  have b24 : v 24 := u3x2 h.g3.c586 (neg2 b62) (neg2 b50)
  exact u4x4 h.g0.c140 (neg2 b6) (neg2 b12) (neg2 b24) (neg2 b27)

theorem d748 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 43 ∨ ¬ v 35 ∨ ¬ v 51 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g3.c579 (neg2 b61) (neg2 b43)
  have b31 : v 31 := u3x2 h.g3.c588 (neg2 b61) (neg2 b51)
  exact u4x4 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b31) (neg2 b35)

theorem d749 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 35 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u2x1 h.g3.c578 (neg2 b63)
  have b31 : v 31 := u2x1 h.g3.c587 (neg2 b63)
  exact u4x4 h.g0.c78 (neg2 b5) (neg2 b13) (neg2 b31) (neg2 b35)

theorem d750 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b58 : ¬ v 58 := u2x0 h.g3.c575 b44
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b9) (neg2 b13) (neg2 b19)
  have b60 : ¬ v 60 := u3x0 (d729 v h) (neg2 b19) (neg2 b9)
  have b16 : v 16 := u3x0 h.g1.c372 b44 b21
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b2 : ¬ v 2 := u4x0 h.g0.c30 (neg2 b9) (neg2 b16) (neg2 b19)
  have b45 : ¬ v 45 := u3x1 h.g3.c562 (neg2 b59) b2
  have b46 : v 46 := u2x1 h.g3.c576 (neg2 b59)
  have b48 : v 48 := u3x0 (d742 v h) (neg2 b19) (neg2 b9)
  have b10 : ¬ v 10 := u3x0 (d745 v h) (neg2 b19) (neg2 b9)
  have b68 : ¬ v 68 := u3x0 h.g4.c619 (neg2 b46) b10
  have b51 : v 51 := u3x1 h.g3.c506 b10 (neg2 b46)
  have b12 : v 12 := u3x1 h.g3.c512 b10 (neg2 b46)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b26 : ¬ v 26 := u3x0 (d746 v h) (neg2 b19) (neg2 b9)
  have b49 : ¬ v 49 := u3x1 h.g4.c624 (neg2 b67) b26
  have b18 : v 18 := u3x0 h.g2.c470 b49 (neg2 b48)
  have b8 : v 8 := u3x0 h.g2.c461 b49 (neg2 b46)
  have b7 : ¬ v 7 := u4x0 h.g0.c37 (neg2 b9) (neg2 b18) (neg2 b19)
  have b20 : ¬ v 20 := u4x3 h.g0.c122 (neg2 b8) (neg2 b12) (neg2 b18)
  have b15 : v 15 := u3x0 h.g1.c333 b20 b21
  have b30 : ¬ v 30 := u4x3 h.g1.c211 (neg2 b15) (neg2 b16) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g0.c108 (neg2 b8) (neg2 b15) (neg2 b18)
  have b52 : ¬ v 52 := u3x2 h.g2.c389 b30 b44
  have b35 : v 35 := u3x2 h.g2.c390 b30 b44
  have b63 : ¬ v 63 := u3x0 (d749 v h) (neg2 b35) (neg2 b13)
  have b50 : v 50 := u3x2 h.g2.c451 b7 b49
  have b43 : v 43 := u3x1 h.g1.c317 b3 (neg2 b46)
  have b27 : v 27 := u3x1 h.g3.c529 b26 b52
  have b61 : ¬ v 61 := u5x0 (d748 v h) (neg2 b43) (neg2 b35) (neg2 b51) (neg2 b13)
  have b62 : ¬ v 62 := u5x0 (d747 v h) (neg2 b27) (neg2 b50) (neg2 b12) (neg2 b46)
  exact u3x3 h.g3.c577 b61 b62 b63

theorem d751 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 11 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x0 h.g2.c472 (neg2 b47) b50
  have b7 : v 7 := u3x0 h.g2.c457 b11 b50
  exact u4x4 h.g0.c39 (neg2 b7) (neg2 b13) (neg2 b18) (neg2 b21)

theorem d753 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 10 ∨ ¬ v 26 ∨ v 48 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u4x2 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b10)
  have b24 : ¬ v 24 := u4x2 h.g0.c55 (neg2 b5) (neg2 b9) (neg2 b26)
  have b12 : v 12 := u3x1 h.g2.c421 b6 b48
  have b27 : v 27 := u3x1 h.g2.c430 b24 b48
  exact u4x4 h.g0.c145 (neg2 b10) (neg2 b12) (neg2 b26) (neg2 b27)

theorem d754 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 47 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b67 : ¬ v 67 := u3x0 h.g4.c621 (neg2 b47) b19
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b48 : ¬ v 48 := u3x2 h.g3.c518 b19 (neg2 b47)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b9) (neg2 b13) (neg2 b26)
  have b23 : v 23 := u3x0 h.g1.c381 b44 b28
  have b2 : ¬ v 2 := u4x0 h.g0.c51 (neg2 b9) (neg2 b23) (neg2 b26)
  have b45 : ¬ v 45 := u3x2 h.g1.c362 b2 b44
  have b46 : v 46 := u3x2 h.g1.c361 b2 b44
  have b10 : v 10 := u3x2 h.g4.c619 (neg2 b68) (neg2 b46)
  have b5 : ¬ v 5 := u5x0 (d753 v h) (neg2 b10) (neg2 b26) b48 (neg2 b9)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b29 : v 29 := u3x0 h.g1.c343 b43 b45
  have b22 : v 22 := u3x0 h.g1.c334 b43 b45
  exact u4x4 h.g1.c253 (neg2 b22) (neg2 b23) (neg2 b29) (neg2 b30)

theorem d755 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 47 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b67 : ¬ v 67 := u3x0 h.g4.c621 (neg2 b47) b19
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b26 : ¬ v 26 := u3x0 (d754 v h) (neg2 b47) (neg2 b9)
  have b50 : ¬ v 50 := u3x1 h.g4.c625 (neg2 b68) b26
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b18 : v 18 := u3x0 h.g2.c472 (neg2 b47) b50
  have b7 : ¬ v 7 := u4x0 h.g0.c39 (neg2 b13) (neg2 b18) (neg2 b21)
  have b43 : ¬ v 43 := u3x1 h.g2.c454 b7 b50
  have b11 : v 11 := u5x1 (d751 v h) b50 (neg2 b21) (neg2 b47) (neg2 b13)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b52 : v 52 := u3x2 h.g3.c517 b19 (neg2 b47)
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b48 : ¬ v 48 := u3x2 h.g3.c518 b19 (neg2 b47)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b9) (neg2 b13) (neg2 b10)
  have b12 : ¬ v 12 := u4x3 h.g0.c19 (neg2 b9) (neg2 b11) (neg2 b10)
  have b2 : ¬ v 2 := u8x5 (d689 v h) (neg2 b11) b48 (neg2 b30) (neg2 b52) b50 (neg2 b10) (neg2 b9)
  have b3 : v 3 := u3x0 h.g1.c318 b43 b14
  have b8 : v 8 := u3x0 h.g2.c468 b12 b14
  have b45 : ¬ v 45 := u3x2 h.g1.c362 b2 b44
  have b15 : ¬ v 15 := u4x2 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b18)
  exact u3x3 h.g1.c328 b15 (neg2 b47) b45

theorem d756 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b67 : ¬ v 67 := u3x0 h.g4.c621 (neg2 b47) b19
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b10 : ¬ v 10 := u3x0 (d755 v h) (neg2 b47) (neg2 b9)
  have b46 : ¬ v 46 := u3x1 h.g4.c619 (neg2 b68) b10
  have b16 : v 16 := u3x0 h.g1.c370 b44 b46
  have b2 : v 2 := u3x0 h.g1.c361 b44 b46
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d757 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 2 ∨ ¬ v 48 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b20 : v 20 := u3x1 h.g3.c521 b19 (neg2 b48)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b28 : ¬ v 28 := u4x3 h.g0.c53 (neg2 b2) (neg2 b13) (neg2 b23)
  have b26 : ¬ v 26 := u4x3 h.g0.c51 (neg2 b2) (neg2 b9) (neg2 b23)
  have b27 : ¬ v 27 := u4x3 h.g0.c199 (neg2 b16) (neg2 b20) (neg2 b23)
  exact u3x3 h.g3.c531 b26 b27 b28

theorem d758 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 48 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b20 : v 20 := u3x1 h.g3.c521 b19 (neg2 b48)
  have b51 : v 51 := u3x1 h.g3.c515 b19 (neg2 b48)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c31 (neg2 b2) (neg2 b16) (neg2 b20)
  have b23 : ¬ v 23 := u4x0 (d757 v h) (neg2 b2) (neg2 b48) (neg2 b9)
  have b50 : ¬ v 50 := u3x2 h.g1.c380 b23 b44
  have b32 : v 32 := u3x0 h.g2.c481 (neg2 b51) b50
  have b7 : v 7 := u3x0 h.g2.c457 b11 b50
  have b30 : ¬ v 30 := u4x2 h.g0.c71 (neg2 b2) (neg2 b7) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32)
  exact u3x3 h.g2.c390 b30 b44 b35

theorem d759 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b68 : ¬ v 68 := u3x0 h.g4.c622 (neg2 b48) b19
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b51 : v 51 := u3x1 h.g3.c515 b19 (neg2 b48)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b50 : ¬ v 50 := u3x2 h.g1.c380 b23 b44
  have b28 : v 28 := u3x2 h.g1.c381 b23 b44
  have b32 : v 32 := u3x0 h.g2.c481 (neg2 b51) b50
  have b7 : v 7 := u3x0 h.g2.c454 (neg2 b43) b50
  have b26 : ¬ v 26 := u4x2 h.g0.c62 (neg2 b9) (neg2 b13) (neg2 b28)
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32)
  have b49 : ¬ v 49 := u3x1 h.g4.c624 (neg2 b67) b26
  have b30 : v 30 := u3x0 h.g2.c390 b44 b35
  have b18 : v 18 := u3x0 h.g2.c470 b49 (neg2 b48)
  exact u4x4 h.g1.c218 (neg2 b16) (neg2 b18) (neg2 b30) (neg2 b32)

theorem d761 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 20 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g4.c601 (neg2 b65) (neg2 b46)
  have b18 : v 18 := u3x2 h.g4.c604 (neg2 b65) (neg2 b48)
  exact u4x4 h.g0.c122 (neg2 b8) (neg2 b12) (neg2 b18) (neg2 b20)

theorem d762 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c597 (neg2 b64) (neg2 b43)
  have b32 : v 32 := u3x2 h.g4.c606 (neg2 b64) (neg2 b51)
  exact u4x4 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32) (neg2 b35)

theorem d763 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 48 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b51 : v 51 := u3x1 h.g3.c515 b19 (neg2 b48)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b2 : ¬ v 2 := u3x0 (d758 v h) (neg2 b48) (neg2 b9)
  have b45 : ¬ v 45 := u3x2 h.g1.c362 b2 b44
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b56 : ¬ v 56 := u2x0 h.g3.c558 b45
  have b46 : v 46 := u3x2 h.g1.c361 b2 b44
  have b20 : v 20 := u3x1 h.g3.c521 b19 (neg2 b48)
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b57 : ¬ v 57 := u3x0 (d697 v h) (neg2 b20) (neg2 b12)
  have b55 : v 55 := u3x0 h.g3.c541 b56 b57
  have b43 : v 43 := u2x1 h.g3.c557 (neg2 b55)
  have b23 : v 23 := u4x0 (d759 v h) (neg2 b43) (neg2 b48) (neg2 b9)
  have b27 : ¬ v 27 := u4x3 h.g0.c199 (neg2 b16) (neg2 b20) (neg2 b23)
  have b22 : v 22 := u3x0 h.g1.c340 b27 b45
  have b30 : ¬ v 30 := u4x3 h.g1.c253 (neg2 b22) (neg2 b23) (neg2 b29)
  have b35 : v 35 := u3x2 h.g2.c390 b30 b44
  have b65 : ¬ v 65 := u5x0 (d761 v h) (neg2 b12) (neg2 b46) (neg2 b20) (neg2 b48)
  have b64 : ¬ v 64 := u5x0 (d762 v h) (neg2 b35) (neg2 b43) (neg2 b51) (neg2 b13)
  have b66 : v 66 := u3x2 h.g3.c595 b64 b65
  have b7 : v 7 := u2x1 h.g3.c596 (neg2 b66)
  have b32 : v 32 := u2x1 h.g4.c605 (neg2 b66)
  exact u4x4 h.g0.c81 (neg2 b7) (neg2 b13) (neg2 b32) (neg2 b35)

theorem d764 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b47 : ¬ v 47 := u2x0 (d756 v h) (neg2 b9)
  have b19 : ¬ v 19 := u2x0 (d750 v h) (neg2 b9)
  have b44 : ¬ v 44 := u2x0 (d738 v h) (neg2 b9)
  have b58 : ¬ v 58 := u2x0 h.g3.c575 b44
  have b51 : v 51 := u3x1 h.g3.c515 b19 (neg2 b48)
  have b20 : v 20 := u3x1 h.g3.c521 b19 (neg2 b48)
  have b2 : ¬ v 2 := u3x0 (d758 v h) (neg2 b48) (neg2 b9)
  have b60 : ¬ v 60 := u2x0 h.g3.c560 b2
  have b45 : ¬ v 45 := u3x2 h.g1.c362 b2 b44
  have b46 : v 46 := u3x2 h.g1.c361 b2 b44
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b6 : v 6 := u3x0 h.g2.c416 b47 (neg2 b46)
  have b12 : ¬ v 12 := u3x0 (d763 v h) (neg2 b48) (neg2 b9)
  have b10 : v 10 := u3x0 h.g3.c512 b12 (neg2 b46)
  have b8 : v 8 := u3x0 h.g2.c467 b12 (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c323 b12 (neg2 b46)
  have b32 : ¬ v 32 := u4x3 h.g0.c150 (neg2 b3) (neg2 b8) (neg2 b29)
  have b50 : v 50 := u3x2 h.g2.c481 b32 (neg2 b51)
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  have b27 : ¬ v 27 := u5x1 (d727 v h) (neg2 b59) (neg2 b50) (neg2 b20) (neg2 b48)
  have b26 : v 26 := u3x0 h.g3.c530 b27 (neg2 b50)
  exact u4x4 h.g0.c139 (neg2 b6) (neg2 b10) (neg2 b24) (neg2 b26)

theorem d765 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected z)
  have b13 : v 13 := u2x0 (d715 v h) (neg2 b9)
  have b47 : ¬ v 47 := u2x0 (d756 v h) (neg2 b9)
  have b48 : ¬ v 48 := u2x0 (d764 v h) (neg2 b9)
  have b5 : v 5 := u3x0 h.g2.c406 b47 b48
  have b38 : v 38 := u3x0 h.g2.c442 b47 b48
  have b6 : v 6 := u3x0 h.g2.c415 b47 b48
  have b10 : ¬ v 10 := u4x3 h.g0.c13 (neg2 b5) (neg2 b9) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b40 : ¬ v 40 := u4x3 h.g0.c97 (neg2 b5) (neg2 b9) (neg2 b38)
  have b42 : ¬ v 42 := u4x3 h.g0.c99 (neg2 b5) (neg2 b13) (neg2 b38)
  have b12 : v 12 := u3x1 h.g3.c513 b10 b14
  have b41 : v 41 := u3x1 h.g3.c540 b40 b42
  exact u4x4 h.g0.c182 (neg2 b6) (neg2 b12) (neg2 b38) (neg2 b41)

theorem d767 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 24 ∨ v 13 ∨ ¬ v 2 ∨ ¬ v 21 ∨ ¬ v 67 ∨ ¬ v 46 ∨ ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 51 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b43 : ¬ v 43 := u3x1 h.g4.c615 (neg2 b67) b9
  have b35 : ¬ v 35 := u4x3 h.g1.c267 (neg2 b24) (neg2 b28) (neg2 b31)
  have b30 : v 30 := u3x0 h.g2.c390 b44 b35
  have b29 : v 29 := u3x0 h.g1.c348 (neg2 b51) b35
  have b5 : ¬ v 5 := u4x1 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b31)
  have b49 : v 49 := u5x4 (d652 v h) (neg2 b46) (neg2 b29) b43 (neg2 b32)
  have b47 : v 47 := u3x1 h.g2.c408 b5 b13
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  have b19 : v 19 := u3x2 h.g4.c621 (neg2 b67) (neg2 b47)
  exact u4x4 h.g1.c209 (neg2 b19) (neg2 b21) (neg2 b26) (neg2 b28)

theorem d772 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 24 ∨ ¬ v 31 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b13 : v 13 := u3x2 h.g3.c501 b9 (neg2 b43)
  have b5 : v 5 := u3x0 h.g2.c409 (neg2 b43) b48
  have b52 : v 52 := u3x2 h.g3.c499 b9 (neg2 b43)
  have b28 : ¬ v 28 := u4x3 h.g0.c57 (neg2 b5) (neg2 b13) (neg2 b24)
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b23 : v 23 := u3x0 h.g1.c381 b44 b28
  exact u4x4 h.g1.c259 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d778 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 27 ∨ ¬ v 31 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b23 : v 23 := u3x0 h.g1.c379 b44 b46
  have b37 : v 37 := u3x0 h.g2.c397 b44 b46
  have b30 : v 30 := u3x0 h.g2.c388 b44 b46
  have b41 : ¬ v 41 := u4x3 h.g1.c283 (neg2 b23) (neg2 b27) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g1.c301 (neg2 b30) (neg2 b31) (neg2 b37)
  exact u3x3 h.g2.c448 b38 b41 b48

theorem d779 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 27 ∨ v 49 ∨ ¬ v 51 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b8 : v 8 := u3x0 h.g2.c461 b49 (neg2 b46)
  have b6 : ¬ v 6 := u4x0 h.g0.c159 (neg2 b8) (neg2 b31) (neg2 b32)
  have b12 : v 12 := u3x1 h.g2.c421 b6 b48
  have b38 : v 38 := u3x0 h.g2.c448 b41 b48
  have b39 : ¬ v 39 := u4x3 h.g1.c306 (neg2 b31) (neg2 b32) (neg2 b38)
  have b42 : v 42 := u3x2 h.g2.c489 b39 b49
  have b50 : v 50 := u3x2 h.g2.c493 b39 b41
  have b35 : ¬ v 35 := u4x1 h.g1.c309 (neg2 b31) (neg2 b38) (neg2 b42)
  have b43 : v 43 := u5x0 (d655 v h) (neg2 b27) (neg2 b12) (neg2 b46) (neg2 b50)
  have b29 : v 29 := u3x0 h.g1.c348 (neg2 b51) b35
  have b45 : ¬ v 45 := u3x2 h.g3.c500 b9 (neg2 b43)
  have b36 : ¬ v 36 := u4x2 h.g1.c296 (neg2 b29) (neg2 b31) (neg2 b38)
  exact u3x3 h.g1.c358 b36 b41 b45

theorem d780 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b43 : v 43 := u5x0 (d655 v h) (neg2 b27) (neg2 b12) (neg2 b46) (neg2 b50)
  have b67 : ¬ v 67 := u3x0 h.g4.c615 (neg2 b43) b9
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b10 : v 10 := u3x2 h.g4.c619 (neg2 b68) (neg2 b46)
  have b26 : v 26 := u3x2 h.g4.c625 (neg2 b68) (neg2 b50)
  exact u4x4 h.g0.c145 (neg2 b10) (neg2 b12) (neg2 b26) (neg2 b27)

theorem d781 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 27 ∨ v 49 ∨ ¬ v 51 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x0 h.g2.c461 b49 (neg2 b46)
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b6 : ¬ v 6 := u4x0 h.g0.c159 (neg2 b8) (neg2 b31) (neg2 b32)
  have b12 : v 12 := u3x1 h.g2.c421 b6 b48
  have b41 : v 41 := u7x0 (d779 v h) (neg2 b32) (neg2 b46) (neg2 b27) b49 (neg2 b51) b48
  have b39 : ¬ v 39 := u4x2 h.g0.c185 (neg2 b8) (neg2 b12) (neg2 b41)
  have b50 : v 50 := u3x2 h.g2.c487 b39 b49
  exact u4x4 (d780 v h) (neg2 b50) (neg2 b12) (neg2 b27) (neg2 b46)

theorem d782 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 51 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b47 : v 47 := u3x1 h.g2.c424 b24 b48
  have b49 : ¬ v 49 := u3x1 h.g2.c427 b24 b48
  have b27 : v 27 := u3x1 h.g2.c430 b24 b48
  have b46 : v 46 := u5x0 (d778 v h) (neg2 b27) (neg2 b31) b48 b44
  have b32 : ¬ v 32 := u6x0 (d781 v h) (neg2 b46) (neg2 b27) b49 (neg2 b51) b48
  have b52 : ¬ v 52 := u3x2 h.g2.c479 b32 b49
  have b50 : v 50 := u3x2 h.g2.c481 b32 (neg2 b51)
  have b43 : ¬ v 43 := u3x1 h.g3.c499 b9 b52
  have b11 : v 11 := u3x1 h.g3.c502 b9 b52
  have b19 : v 19 := u3x0 h.g3.c517 (neg2 b47) b52
  have b23 : v 23 := u3x0 h.g1.c380 b44 (neg2 b50)
  have b12 : ¬ v 12 := u4x1 (d780 v h) (neg2 b50) (neg2 b27) (neg2 b46)
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b2 : ¬ v 2 := u4x0 h.g0.c52 (neg2 b11) (neg2 b23) (neg2 b27)
  have b10 : v 10 := u3x0 h.g3.c512 b12 (neg2 b46)
  have b15 : ¬ v 15 := u4x2 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b19)
  have b45 : ¬ v 45 := u3x2 h.g1.c362 b2 b44
  exact u3x3 h.g1.c325 b15 b43 b45

theorem d783 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 34 ∨ ¬ v 46 ∨ v 43 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b6 : v 6 := u3x0 h.g2.c421 b12 b48
  have b8 : v 8 := u3x0 h.g2.c467 b12 (neg2 b46)
  have b22 : ¬ v 22 := u4x2 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g0.c159 (neg2 b6) (neg2 b8) (neg2 b31)
  have b50 : ¬ v 50 := u3x2 h.g1.c335 b22 b43
  exact u3x3 h.g2.c484 b32 b34 b50

theorem d784 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b43 : ¬ v 43 := u5x0 (d772 v h) (neg2 b24) (neg2 b31) b48 b44
  have b46 : v 46 := u5x0 (d778 v h) (neg2 b27) (neg2 b31) b48 b44
  have b34 : ¬ v 34 := u4x3 h.g1.c266 (neg2 b24) (neg2 b27) (neg2 b31)
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b12 : v 12 := u7x0 (d783 v h) b34 (neg2 b46) b43 (neg2 b31) (neg2 b24) b48
  have b6 : ¬ v 6 := u4x0 h.g0.c140 (neg2 b12) (neg2 b24) (neg2 b27)
  have b50 : ¬ v 50 := u4x0 (d780 v h) (neg2 b12) (neg2 b27) (neg2 b46)
  have b22 : ¬ v 22 := u4x2 h.g0.c131 (neg2 b3) (neg2 b12) (neg2 b27)
  have b47 : v 47 := u3x1 h.g2.c416 b6 (neg2 b46)
  have b18 : v 18 := u3x0 h.g2.c472 (neg2 b47) b50
  have b32 : v 32 := u3x0 h.g2.c484 b34 b50
  have b45 : v 45 := u3x2 h.g1.c334 b22 b43
  have b28 : v 28 := u3x2 h.g1.c336 b22 b43
  have b68 : ¬ v 68 := u3x0 h.g4.c616 (neg2 b45) b9
  have b51 : v 51 := u3x1 h.g3.c497 b9 (neg2 b45)
  have b11 : v 11 := u3x1 h.g3.c503 b9 (neg2 b45)
  have b2 : v 2 := u3x0 h.g1.c362 b44 (neg2 b45)
  have b35 : ¬ v 35 := u4x3 h.g1.c267 (neg2 b24) (neg2 b28) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c63 (neg2 b11) (neg2 b27) (neg2 b28)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b30 : v 30 := u3x0 h.g2.c390 b44 b35
  have b21 : ¬ v 21 := u11x4 (d767 v h) (neg2 b28) (neg2 b24) b13 (neg2 b2) (neg2 b67) (neg2 b46) (neg2 b32) (neg2 b31) (neg2 b51) b44
  have b16 : ¬ v 16 := u4x0 h.g1.c218 (neg2 b18) (neg2 b30) (neg2 b32)
  exact u3x3 h.g1.c372 b16 b44 b21

theorem d785 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 18 ∨ ¬ v 47 ∨ ¬ v 32 ∨ ¬ v 46 ∨ v 27 ∨ v 43 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b45 : v 45 := u3x2 h.g1.c340 b22 b27
  have b28 : v 28 := u3x2 h.g1.c342 b22 b27
  have b68 : ¬ v 68 := u3x0 h.g4.c616 (neg2 b45) b9
  have b51 : v 51 := u3x1 h.g3.c497 b9 (neg2 b45)
  have b35 : ¬ v 35 := u4x3 h.g1.c267 (neg2 b24) (neg2 b28) (neg2 b31)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b30 : v 30 := u3x0 h.g2.c390 b44 b35
  have b29 : v 29 := u3x0 h.g1.c348 (neg2 b51) b35
  have b19 : v 19 := u3x2 h.g4.c621 (neg2 b67) (neg2 b47)
  have b16 : ¬ v 16 := u4x0 h.g1.c218 (neg2 b18) (neg2 b30) (neg2 b32)
  have b49 : v 49 := u5x4 (d652 v h) (neg2 b46) (neg2 b29) b43 (neg2 b32)
  have b21 : v 21 := u3x2 h.g1.c372 b16 b44
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  exact u4x4 h.g1.c209 (neg2 b19) (neg2 b21) (neg2 b26) (neg2 b28)

theorem d786 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 47 ∨ v 44 ∨ ¬ v 32 ∨ ¬ v 46 ∨ v 27 ∨ v 43 ∨ ¬ v 31 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : v 22 := u10x0 (d785 v h) (neg2 b18) (neg2 b47) (neg2 b32) (neg2 b46) b27 b43 (neg2 b31) (neg2 b24) b44
  have b29 : ¬ v 29 := u4x2 h.g1.c254 (neg2 b22) (neg2 b24) (neg2 b31)
  have b52 : ¬ v 52 := u3x2 h.g1.c344 b29 b43
  have b35 : v 35 := u3x2 h.g1.c345 b29 b43
  have b19 : v 19 := u3x0 h.g3.c517 (neg2 b47) b52
  have b26 : v 26 := u3x0 h.g3.c529 b27 b52
  have b21 : ¬ v 21 := u4x1 h.g1.c228 (neg2 b18) (neg2 b32) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g0.c193 (neg2 b19) (neg2 b22) (neg2 b26)
  exact u3x3 h.g1.c327 b15 b43 b21

theorem d787 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 32 ∨ v 50 ∨ ¬ v 46 ∨ v 27 ∨ v 43 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b18 : v 18 := u3x0 h.g2.c472 (neg2 b47) b50
  exact u9x9 (d786 v h) (neg2 b18) (neg2 b47) b44 (neg2 b32) (neg2 b46) b27 b43 (neg2 b31) (neg2 b24)

theorem d788 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 50 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u5x0 (d784 v h) (neg2 b31) (neg2 b24) b48 b44
  have b43 : ¬ v 43 := u5x0 (d772 v h) (neg2 b24) (neg2 b31) b48 b44
  have b47 : ¬ v 47 := u9x0 (d787 v h) (neg2 b32) b50 (neg2 b46) b27 b43 (neg2 b31) (neg2 b24) b44
  have b5 : v 5 := u3x0 h.g2.c406 b47 b48
  have b6 : v 6 := u3x0 h.g2.c415 b47 b48
  have b7 : ¬ v 7 := u4x1 h.g0.c75 (neg2 b5) (neg2 b31) (neg2 b32)
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  exact u3x3 h.g2.c457 b7 b11 b50

theorem d789 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b43 : ¬ v 43 := u5x0 (d772 v h) (neg2 b24) (neg2 b31) b48 b44
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b32 : ¬ v 32 := u8x0 (d788 v h) b50 (neg2 b12) (neg2 b46) (neg2 b31) (neg2 b24) b48 b44
  have b34 : v 34 := u3x1 h.g2.c484 b32 b50
  have b51 : ¬ v 51 := u3x1 h.g2.c481 b32 b50
  have b29 : ¬ v 29 := u4x2 h.g0.c152 (neg2 b3) (neg2 b12) (neg2 b34)
  have b45 : ¬ v 45 := u3x2 h.g3.c497 b9 b51
  exact u3x3 h.g1.c343 b29 b43 b45

theorem d790 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 32 ∨ ¬ v 46 ∨ v 27 ∨ v 43 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b66 : ¬ v 66 := u2x0 h.g4.c605 b32
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b23 : v 23 := u3x0 h.g1.c380 b44 (neg2 b50)
  have b26 : v 26 := u3x0 h.g3.c530 b27 (neg2 b50)
  have b22 : v 22 := u3x0 h.g1.c341 b27 (neg2 b50)
  have b30 : ¬ v 30 := u4x2 h.g1.c259 (neg2 b23) (neg2 b24) (neg2 b31)
  have b10 : ¬ v 10 := u4x1 h.g0.c130 (neg2 b3) (neg2 b22) (neg2 b26)
  have b29 : ¬ v 29 := u4x2 h.g1.c254 (neg2 b22) (neg2 b24) (neg2 b31)
  have b52 : ¬ v 52 := u3x2 h.g2.c389 b30 b44
  have b12 : v 12 := u3x1 h.g3.c512 b10 (neg2 b46)
  have b51 : v 51 := u3x1 h.g3.c506 b10 (neg2 b46)
  have b45 : v 45 := u3x2 h.g1.c343 b29 b43
  have b11 : v 11 := u3x1 h.g3.c502 b9 b52
  have b64 : ¬ v 64 := u3x0 h.g4.c606 (neg2 b51) b32
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b8 : v 8 := u3x2 h.g4.c601 (neg2 b65) (neg2 b46)
  have b7 : v 7 := u3x2 h.g3.c598 (neg2 b65) (neg2 b45)
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d791 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 46 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b43 : ¬ v 43 := u5x0 (d772 v h) (neg2 b24) (neg2 b31) b48 b44
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b27 : ¬ v 27 := u5x0 (d784 v h) (neg2 b31) (neg2 b24) b48 b44
  have b50 : ¬ v 50 := u8x0 (d790 v h) b32 (neg2 b46) b27 b43 (neg2 b31) (neg2 b24) b44
  have b12 : ¬ v 12 := u7x1 (d789 v h) b50 (neg2 b46) (neg2 b31) (neg2 b24) b48 b44
  have b51 : ¬ v 51 := u3x1 h.g2.c481 b32 b50
  have b6 : v 6 := u3x0 h.g2.c421 b12 b48
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b29 : ¬ v 29 := u4x2 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b31)
  exact u3x3 h.g1.c344 b29 b43 (neg2 b52)

theorem d792 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 31 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u3x0 h.g2.c421 b12 b48
  have b8 : v 8 := u3x0 h.g2.c467 b12 (neg2 b46)
  exact u4x4 h.g0.c159 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d793 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 31 ∨ ¬ v 24 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b27 : ¬ v 27 := u5x0 (d784 v h) (neg2 b31) (neg2 b24) b48 b44
  have b43 : ¬ v 43 := u5x0 (d772 v h) (neg2 b24) (neg2 b31) b48 b44
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b32 : v 32 := u6x0 (d791 v h) (neg2 b46) (neg2 b31) (neg2 b24) b48 b44
  have b12 : v 12 := u5x0 (d792 v h) (neg2 b32) (neg2 b46) (neg2 b31) b48
  have b50 : v 50 := u7x0 (d789 v h) (neg2 b12) (neg2 b46) (neg2 b31) (neg2 b24) b48 b44
  have b23 : v 23 := u3x0 h.g1.c380 b44 (neg2 b50)
  have b22 : v 22 := u3x0 h.g1.c341 b27 (neg2 b50)
  have b30 : ¬ v 30 := u4x2 h.g1.c259 (neg2 b23) (neg2 b24) (neg2 b31)
  have b6 : ¬ v 6 := u4x1 h.g0.c128 (neg2 b3) (neg2 b22) (neg2 b24)
  have b29 : ¬ v 29 := u4x2 h.g1.c254 (neg2 b22) (neg2 b24) (neg2 b31)
  have b52 : ¬ v 52 := u3x2 h.g2.c389 b30 b44
  have b47 : v 47 := u3x1 h.g2.c416 b6 (neg2 b46)
  have b45 : v 45 := u3x2 h.g1.c343 b29 b43
  have b11 : v 11 := u3x1 h.g3.c502 b9 b52
  have b18 : ¬ v 18 := u9x0 (d786 v h) (neg2 b47) b44 (neg2 b32) (neg2 b46) b27 b43 (neg2 b31) (neg2 b24)
  have b66 : ¬ v 66 := u2x0 h.g4.c602 b18
  have b64 : ¬ v 64 := u3x0 h.g4.c603 (neg2 b47) b18
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b8 : v 8 := u3x2 h.g4.c601 (neg2 b65) (neg2 b46)
  have b7 : v 7 := u3x2 h.g3.c598 (neg2 b65) (neg2 b45)
  exact u4x4 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d794 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 24 ∨ v 44 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b46 : ¬ v 46 := u5x0 (d793 v h) (neg2 b31) (neg2 b24) b48 b44
  have b23 : v 23 := u3x0 h.g1.c379 b44 b46
  have b30 : v 30 := u3x0 h.g2.c388 b44 b46
  exact u4x4 h.g1.c259 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d795 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 15 ∨ ¬ v 30 ∨ v 45 ∨ ¬ v 34 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x0 h.g1.c370 b44 b46
  have b23 : v 23 := u3x0 h.g1.c379 b44 b46
  have b22 : ¬ v 22 := u4x2 h.g0.c190 (neg2 b15) (neg2 b16) (neg2 b23)
  have b27 : ¬ v 27 := u4x1 h.g1.c262 (neg2 b23) (neg2 b30) (neg2 b34)
  exact u3x3 h.g1.c340 b22 b27 b45

theorem d796 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 43 ∨ ¬ v 21 ∨ ¬ v 13 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x2 h.g3.c597 (neg2 b64) (neg2 b43)
  have b18 : v 18 := u3x2 h.g4.c603 (neg2 b64) (neg2 b47)
  exact u4x4 h.g0.c39 (neg2 b7) (neg2 b13) (neg2 b18) (neg2 b21)

theorem d797 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 52 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g4.c601 (neg2 b65) (neg2 b46)
  have b32 : v 32 := u3x2 h.g4.c607 (neg2 b65) (neg2 b52)
  exact u4x4 h.g0.c164 (neg2 b8) (neg2 b12) (neg2 b32) (neg2 b34)

theorem d798 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 34 ∨ v 51 ∨ ¬ v 47 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b45 : ¬ v 45 := u3x2 h.g3.c497 b9 b51
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b15 : v 15 := u3x0 h.g1.c328 (neg2 b47) b45
  have b46 : v 46 := u6x0 (d795 v h) (neg2 b15) (neg2 b30) b45 (neg2 b34) b44
  have b10 : v 10 := u3x0 h.g3.c506 b51 (neg2 b46)
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b27 : ¬ v 27 := u4x1 h.g1.c262 (neg2 b23) (neg2 b30) (neg2 b34)
  have b22 : v 22 := u3x0 h.g1.c340 b27 b45
  have b16 : ¬ v 16 := u4x1 h.g0.c190 (neg2 b15) (neg2 b22) (neg2 b23)
  have b29 : ¬ v 29 := u4x2 h.g1.c253 (neg2 b22) (neg2 b23) (neg2 b30)
  have b21 : v 21 := u3x2 h.g1.c372 b16 b44
  have b43 : v 43 := u3x1 h.g1.c343 b29 b45
  have b28 : ¬ v 28 := u4x3 h.g0.c195 (neg2 b15) (neg2 b21) (neg2 b22)
  have b26 : v 26 := u3x0 h.g3.c525 b51 b28
  have b3 : ¬ v 3 := u4x0 h.g0.c130 (neg2 b10) (neg2 b22) (neg2 b26)
  have b12 : v 12 := u3x1 h.g1.c322 b3 b45
  have b64 : ¬ v 64 := u5x0 (d796 v h) (neg2 b43) (neg2 b21) (neg2 b13) (neg2 b47)
  have b65 : ¬ v 65 := u5x0 (d797 v h) (neg2 b12) (neg2 b46) (neg2 b52) (neg2 b34)
  have b66 : v 66 := u3x2 h.g3.c595 b64 b65
  have b7 : v 7 := u2x1 h.g3.c596 (neg2 b66)
  have b18 : v 18 := u2x1 h.g4.c602 (neg2 b66)
  exact u4x4 h.g0.c39 (neg2 b7) (neg2 b13) (neg2 b18) (neg2 b21)

theorem d799 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b31 : ¬ v 31 := u4x0 (d794 v h) (neg2 b24) b44 b48
  have b47 : v 47 := u3x1 h.g2.c433 b31 b48
  have b51 : ¬ v 51 := u3x1 h.g2.c436 b31 b48
  have b34 : v 34 := u3x1 h.g2.c439 b31 b48
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b45 : ¬ v 45 := u3x2 h.g3.c497 b9 b51
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b23 : ¬ v 23 := u5x0 (d798 v h) (neg2 b34) b51 (neg2 b47) b44
  have b28 : v 28 := u3x2 h.g1.c381 b23 b44
  have b5 : ¬ v 5 := u4x0 h.g0.c57 (neg2 b13) (neg2 b24) (neg2 b28)
  have b43 : ¬ v 43 := u3x1 h.g2.c409 b5 b48
  have b29 : v 29 := u3x0 h.g1.c344 b43 (neg2 b52)
  have b22 : v 22 := u3x0 h.g1.c334 b43 b45
  have b3 : v 3 := u3x0 h.g1.c316 b43 b45
  have b12 : ¬ v 12 := u4x1 h.g0.c152 (neg2 b3) (neg2 b29) (neg2 b34)
  have b6 : ¬ v 6 := u4x1 h.g0.c128 (neg2 b3) (neg2 b22) (neg2 b24)
  exact u3x3 h.g2.c421 b6 b12 b48

theorem d800 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b24 : ¬ v 24 := u3x0 (d799 v h) b48 b44
  have b47 : v 47 := u3x1 h.g2.c424 b24 b48
  have b51 : ¬ v 51 := u4x1 (d782 v h) b24 b48 b44
  have b45 : ¬ v 45 := u3x2 h.g3.c497 b9 b51
  have b15 : v 15 := u3x0 h.g1.c328 (neg2 b47) b45
  have b49 : ¬ v 49 := u3x1 h.g2.c427 b24 b48
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b32 : v 32 := u3x0 h.g2.c479 b49 (neg2 b52)
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b23 : ¬ v 23 := u5x0 (d798 v h) (neg2 b34) b51 (neg2 b47) b44
  have b46 : v 46 := u6x0 (d795 v h) (neg2 b15) (neg2 b30) b45 (neg2 b34) b44
  have b50 : ¬ v 50 := u3x2 h.g1.c380 b23 b44
  have b8 : v 8 := u3x0 h.g2.c461 b49 (neg2 b46)
  have b18 : v 18 := u3x0 h.g2.c472 (neg2 b47) b50
  have b12 : ¬ v 12 := u4x1 h.g0.c164 (neg2 b8) (neg2 b32) (neg2 b34)
  have b3 : ¬ v 3 := u4x0 h.g0.c108 (neg2 b8) (neg2 b15) (neg2 b18)
  exact u3x3 h.g1.c323 b3 b12 (neg2 b46)

theorem d801 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b24 : ¬ v 24 := u3x0 (d799 v h) b48 b44
  have b47 : v 47 := u3x1 h.g2.c424 b24 b48
  have b49 : ¬ v 49 := u3x1 h.g2.c427 b24 b48
  have b27 : v 27 := u3x1 h.g2.c430 b24 b48
  have b51 : ¬ v 51 := u4x1 (d782 v h) b24 b48 b44
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b45 : ¬ v 45 := u3x2 h.g3.c497 b9 b51
  have b32 : v 32 := u3x0 h.g2.c479 b49 (neg2 b52)
  have b15 : v 15 := u3x0 h.g1.c328 (neg2 b47) b45
  have b34 : ¬ v 34 := u3x0 (d800 v h) b48 b44
  have b31 : v 31 := u3x0 h.g2.c439 b34 b48
  have b29 : v 29 := u3x0 h.g1.c350 b34 (neg2 b52)
  have b46 : v 46 := u5x0 (d778 v h) (neg2 b27) (neg2 b31) b48 b44
  have b18 : ¬ v 18 := u4x1 h.g1.c213 (neg2 b15) (neg2 b29) (neg2 b32)
  have b12 : v 12 := u5x0 (d792 v h) (neg2 b32) (neg2 b46) (neg2 b31) b48
  have b50 : v 50 := u3x2 h.g2.c472 b18 (neg2 b47)
  exact u4x4 (d780 v h) (neg2 b50) (neg2 b12) (neg2 b27) (neg2 b46)

theorem d802 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 51 ∨ v 45 ∨ ¬ v 31 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b48 : v 48 := u2x0 (d801 v h) b44
  have b19 : v 19 := u3x0 h.g3.c515 b51 (neg2 b48)
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b32 : v 32 := u3x0 h.g2.c485 b34 (neg2 b52)
  have b29 : v 29 := u3x0 h.g1.c350 b34 (neg2 b52)
  have b18 : ¬ v 18 := u4x1 h.g1.c218 (neg2 b16) (neg2 b30) (neg2 b32)
  have b49 : v 49 := u3x1 h.g2.c470 b18 (neg2 b48)
  have b47 : ¬ v 47 := u3x1 h.g2.c473 b18 (neg2 b48)
  have b20 : v 20 := u3x1 h.g2.c476 b18 (neg2 b48)
  have b22 : v 22 := u3x0 h.g1.c337 (neg2 b49) b45
  have b61 : ¬ v 61 := u2x0 h.g3.c593 b47
  have b24 : ¬ v 24 := u4x1 h.g1.c254 (neg2 b22) (neg2 b29) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g1.c253 (neg2 b22) (neg2 b29) (neg2 b30)
  have b63 : ¬ v 63 := u2x0 h.g3.c584 b24
  have b46 : v 46 := u3x2 h.g1.c379 b23 b44
  have b62 : v 62 := u3x1 h.g3.c577 b61 b63
  have b6 : v 6 := u3x2 h.g3.c583 (neg2 b62) (neg2 b46)
  have b10 : v 10 := u3x0 h.g3.c506 b51 (neg2 b46)
  have b3 : ¬ v 3 := u4x0 h.g0.c149 (neg2 b6) (neg2 b29) (neg2 b31)
  have b12 : ¬ v 12 := u4x1 h.g0.c124 (neg2 b10) (neg2 b19) (neg2 b20)
  exact u3x3 h.g1.c322 b3 b12 b45

theorem d803 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 45 ∨ ¬ v 31 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b48 : v 48 := u2x0 (d801 v h) b44
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b19 : v 19 := u3x0 h.g3.c515 b51 (neg2 b48)
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b34 : v 34 := u5x0 (d802 v h) b51 b45 (neg2 b31) b44
  have b20 : ¬ v 20 := u4x1 h.g1.c220 (neg2 b16) (neg2 b30) (neg2 b34)
  have b18 : v 18 := u3x0 h.g2.c476 b20 (neg2 b48)
  have b15 : v 15 := u3x0 h.g1.c332 b20 (neg2 b48)
  have b32 : ¬ v 32 := u4x3 h.g1.c218 (neg2 b16) (neg2 b18) (neg2 b30)
  have b29 : ¬ v 29 := u4x2 h.g1.c211 (neg2 b15) (neg2 b16) (neg2 b30)
  have b46 : v 46 := u6x0 (d795 v h) (neg2 b15) (neg2 b30) b45 (neg2 b34) b44
  have b49 : v 49 := u3x1 h.g2.c479 b32 (neg2 b52)
  have b43 : v 43 := u3x1 h.g1.c343 b29 b45
  have b10 : v 10 := u3x0 h.g3.c506 b51 (neg2 b46)
  have b22 : v 22 := u3x0 h.g1.c337 (neg2 b49) b45
  have b3 : ¬ v 3 := u4x0 h.g0.c109 (neg2 b10) (neg2 b15) (neg2 b19)
  have b23 : ¬ v 23 := u4x3 h.g0.c190 (neg2 b15) (neg2 b16) (neg2 b22)
  have b12 : v 12 := u3x1 h.g1.c322 b3 b45
  have b28 : v 28 := u3x2 h.g1.c381 b23 b44
  have b6 : ¬ v 6 := u4x0 h.g0.c161 (neg2 b12) (neg2 b31) (neg2 b34)
  have b63 : ¬ v 63 := u2x0 h.g3.c581 b6
  have b62 : ¬ v 62 := u3x0 h.g3.c583 (neg2 b46) b6
  have b61 : v 61 := u3x0 h.g3.c577 b62 b63
  have b5 : v 5 := u3x2 h.g3.c579 (neg2 b61) (neg2 b43)
  have b24 : v 24 := u3x2 h.g3.c585 (neg2 b61) (neg2 b49)
  exact u4x4 h.g0.c57 (neg2 b5) (neg2 b13) (neg2 b24) (neg2 b28)

theorem d804 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 45 ∨ ¬ v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : ¬ v 15 := u4x0 h.g1.c211 (neg2 b16) (neg2 b29) (neg2 b30)
  have b20 : ¬ v 20 := u4x1 h.g1.c220 (neg2 b16) (neg2 b30) (neg2 b34)
  exact u3x3 h.g1.c331 b15 b20 b45

theorem d806 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 29 ∨ v 45 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d801 v h) b44
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b30 : ¬ v 30 := u5x4 (d634 v h) (neg2 b48) b43 b44 (neg2 b29)
  have b22 : v 22 := u3x0 h.g1.c334 b43 b45
  have b35 : v 35 := u3x2 h.g2.c390 b30 b44
  have b23 : ¬ v 23 := u4x3 h.g0.c190 (neg2 b15) (neg2 b16) (neg2 b22)
  have b28 : ¬ v 28 := u4x1 h.g1.c258 (neg2 b22) (neg2 b29) (neg2 b35)
  exact u3x3 h.g1.c381 b23 b44 b28

theorem d807 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 31 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b48 : v 48 := u2x0 (d801 v h) b44
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b51 : v 51 := u4x0 (d803 v h) b45 (neg2 b31) b44
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b43 : v 43 := u4x0 (d806 v h) (neg2 b29) b45 b44
  have b67 : ¬ v 67 := u3x0 h.g4.c615 (neg2 b43) b9
  have b52 : v 52 := u3x2 h.g3.c499 b9 (neg2 b43)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b32 : v 32 := u3x0 h.g2.c482 (neg2 b51) (neg2 b52)
  have b19 : v 19 := u3x2 h.g4.c622 (neg2 b68) (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g1.c211 (neg2 b16) (neg2 b29) (neg2 b30)
  have b18 : ¬ v 18 := u4x1 h.g1.c218 (neg2 b16) (neg2 b30) (neg2 b32)
  have b47 : ¬ v 47 := u3x1 h.g1.c328 b15 b45
  have b20 : v 20 := u3x1 h.g1.c331 b15 b45
  have b49 : v 49 := u3x1 h.g2.c470 b18 (neg2 b48)
  have b22 : v 22 := u3x0 h.g1.c337 (neg2 b49) b45
  have b23 : ¬ v 23 := u4x1 h.g1.c253 (neg2 b22) (neg2 b29) (neg2 b30)
  have b46 : v 46 := u3x2 h.g1.c379 b23 b44
  have b10 : v 10 := u3x2 h.g4.c619 (neg2 b68) (neg2 b46)
  have b6 : v 6 := u3x0 h.g2.c416 b47 (neg2 b46)
  have b12 : ¬ v 12 := u4x1 h.g0.c124 (neg2 b10) (neg2 b19) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g0.c159 (neg2 b6) (neg2 b31) (neg2 b32)
  exact u3x3 h.g2.c467 b8 b12 (neg2 b46)

theorem d808 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b48 : v 48 := u2x0 (d801 v h) b44
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b45 : v 45 := u3x0 (d807 v h) (neg2 b31) b44
  have b68 : ¬ v 68 := u3x0 h.g4.c616 (neg2 b45) b9
  have b51 : v 51 := u3x1 h.g3.c497 b9 (neg2 b45)
  have b43 : ¬ v 43 := u3x1 h.g3.c500 b9 (neg2 b45)
  have b11 : v 11 := u3x1 h.g3.c503 b9 (neg2 b45)
  have b2 : v 2 := u3x0 h.g1.c362 b44 (neg2 b45)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b2) (neg2 b11) (neg2 b16)
  have b18 : v 18 := u3x0 h.g2.c476 b20 (neg2 b48)
  have b19 : v 19 := u3x0 h.g3.c521 b20 (neg2 b48)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b66 : ¬ v 66 := u2x0 h.g3.c596 b7
  have b65 : ¬ v 65 := u3x0 h.g3.c598 (neg2 b45) b7
  have b49 : v 49 := u3x1 h.g2.c452 b7 (neg2 b45)
  have b64 : v 64 := u3x0 h.g3.c595 b65 b66
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  have b32 : v 32 := u3x2 h.g4.c606 (neg2 b64) (neg2 b51)
  have b23 : ¬ v 23 := u4x2 h.g0.c198 (neg2 b16) (neg2 b19) (neg2 b26)
  have b30 : ¬ v 30 := u4x2 h.g1.c218 (neg2 b16) (neg2 b18) (neg2 b32)
  have b28 : v 28 := u3x2 h.g1.c381 b23 b44
  have b46 : v 46 := u3x2 h.g1.c379 b23 b44
  have b35 : v 35 := u3x2 h.g2.c390 b30 b44
  have b24 : ¬ v 24 := u4x0 h.g1.c267 (neg2 b28) (neg2 b31) (neg2 b35)
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b63 : ¬ v 63 := u2x0 h.g3.c584 b24
  have b61 : ¬ v 61 := u3x0 h.g3.c585 (neg2 b49) b24
  have b10 : ¬ v 10 := u4x1 h.g0.c109 (neg2 b3) (neg2 b15) (neg2 b19)
  have b62 : v 62 := u3x1 h.g3.c577 b61 b63
  have b12 : v 12 := u3x1 h.g3.c512 b10 (neg2 b46)
  have b6 : v 6 := u3x2 h.g3.c583 (neg2 b62) (neg2 b46)
  have b5 : v 5 := u3x2 h.g3.c580 (neg2 b62) (neg2 b45)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d809 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b31 : ¬ v 31 := u2x0 (d808 v h) b44
  have b63 : ¬ v 63 := u2x0 h.g3.c587 b31
  have b48 : v 48 := u2x0 (d801 v h) b44
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b68 : ¬ v 68 := u3x0 h.g4.c616 (neg2 b45) b9
  have b51 : v 51 := u3x1 h.g3.c497 b9 (neg2 b45)
  have b43 : ¬ v 43 := u3x1 h.g3.c500 b9 (neg2 b45)
  have b11 : v 11 := u3x1 h.g3.c503 b9 (neg2 b45)
  have b2 : v 2 := u3x0 h.g1.c362 b44 (neg2 b45)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b61 : ¬ v 61 := u3x0 h.g3.c588 (neg2 b51) b31
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b2) (neg2 b11) (neg2 b16)
  have b62 : v 62 := u3x1 h.g3.c577 b61 b63
  have b18 : v 18 := u3x0 h.g2.c476 b20 (neg2 b48)
  have b19 : v 19 := u3x0 h.g3.c521 b20 (neg2 b48)
  have b5 : v 5 := u3x2 h.g3.c580 (neg2 b62) (neg2 b45)
  have b7 : ¬ v 7 := u4x1 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b18)
  have b49 : v 49 := u3x1 h.g2.c452 b7 (neg2 b45)
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  have b23 : ¬ v 23 := u4x2 h.g0.c198 (neg2 b16) (neg2 b19) (neg2 b26)
  have b46 : v 46 := u3x2 h.g1.c379 b23 b44
  have b3 : v 3 := u3x0 h.g1.c317 b43 (neg2 b46)
  have b6 : v 6 := u3x2 h.g3.c583 (neg2 b62) (neg2 b46)
  have b10 : ¬ v 10 := u4x1 h.g0.c109 (neg2 b3) (neg2 b15) (neg2 b19)
  have b12 : ¬ v 12 := u4x3 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u3x3 h.g3.c512 b10 b12 (neg2 b46)

theorem d810 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b45 : ¬ v 45 := u2x0 (d809 v h) b44
  have b31 : ¬ v 31 := u2x0 (d808 v h) b44
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b52 : ¬ v 52 := u3x2 h.g2.c437 b31 (neg2 b51)
  have b43 : v 43 := u4x0 (d806 v h) (neg2 b29) b45 b44
  exact u3x3 h.g3.c499 b9 (neg2 b43) b52

theorem d811 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b16 : v 16 := u3x0 h.g1.c371 b44 (neg2 b48)
  have b31 : ¬ v 31 := u2x0 (d808 v h) b44
  have b63 : ¬ v 63 := u2x0 h.g3.c587 b31
  have b45 : ¬ v 45 := u2x0 (d809 v h) b44
  have b51 : ¬ v 51 := u2x0 (d810 v h) b44
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b30 : v 30 := u3x0 h.g2.c389 b44 (neg2 b52)
  have b47 : v 47 := u3x1 h.g2.c434 b31 (neg2 b52)
  have b62 : ¬ v 62 := u3x0 h.g3.c589 (neg2 b52) b31
  have b34 : v 34 := u3x1 h.g2.c440 b31 (neg2 b52)
  have b18 : v 18 := u3x0 h.g2.c473 (neg2 b47) (neg2 b48)
  have b23 : ¬ v 23 := u5x0 (d798 v h) (neg2 b34) b51 (neg2 b47) b44
  have b61 : v 61 := u3x0 h.g3.c577 b62 b63
  have b29 : ¬ v 29 := u5x2 (d804 v h) (neg2 b30) (neg2 b34) b45 (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g1.c218 (neg2 b16) (neg2 b18) (neg2 b30)
  have b28 : v 28 := u3x2 h.g1.c381 b23 b44
  have b43 : v 43 := u3x1 h.g1.c343 b29 b45
  have b49 : v 49 := u3x1 h.g2.c479 b32 (neg2 b52)
  have b5 : v 5 := u3x2 h.g3.c579 (neg2 b61) (neg2 b43)
  have b24 : v 24 := u3x2 h.g3.c585 (neg2 b61) (neg2 b49)
  exact u4x4 h.g0.c57 (neg2 b5) (neg2 b13) (neg2 b24) (neg2 b28)

theorem d812 (v : Nat → Prop) (h : Inputs v) : v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected z
  have b48 : v 48 := u2x0 (d801 v h) b44
  exact u2x2 (d811 v h) (neg2 b48) b44

theorem d813 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 27 ∨ ¬ v 50 ∨ ¬ v 34 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b30 : v 30 := u3x2 h.g3.c571 (neg2 b59) (neg2 b52)
  have b23 : v 23 := u3x2 h.g3.c568 (neg2 b59) (neg2 b50)
  exact u4x4 h.g1.c262 (neg2 b23) (neg2 b27) (neg2 b30) (neg2 b34)

theorem d814 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 43 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g3.c564 (neg2 b58) (neg2 b47)
  have b2 : v 2 := u3x2 h.g3.c561 (neg2 b58) (neg2 b43)
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d815 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 43 ∨ v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b63 : ¬ v 63 := u2x0 h.g3.c587 b31
  have b47 : v 47 := u3x1 h.g2.c434 b31 (neg2 b52)
  have b62 : ¬ v 62 := u3x0 h.g3.c589 (neg2 b52) b31
  have b34 : v 34 := u3x1 h.g2.c440 b31 (neg2 b52)
  have b15 : v 15 := u3x0 h.g1.c328 (neg2 b47) b45
  have b61 : v 61 := u3x0 h.g3.c577 b62 b63
  have b6 : v 6 := u3x2 h.g3.c582 (neg2 b61) (neg2 b44)
  have b5 : v 5 := u3x2 h.g3.c579 (neg2 b61) (neg2 b43)
  have b14 : ¬ v 14 := u4x3 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6)
  have b10 : v 10 := u3x0 h.g3.c510 (neg2 b44) b14
  have b8 : v 8 := u3x0 h.g2.c465 (neg2 b44) b14
  have b19 : ¬ v 19 := u4x3 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15)
  have b18 : ¬ v 18 := u4x3 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b15)
  have b21 : v 21 := u3x2 h.g3.c519 b19 (neg2 b47)
  have b50 : v 50 := u3x2 h.g2.c472 b18 (neg2 b47)
  have b26 : v 26 := u3x0 h.g3.c524 b51 (neg2 b50)
  have b22 : ¬ v 22 := u4x2 h.g0.c130 (neg2 b3) (neg2 b10) (neg2 b26)
  have b27 : v 27 := u3x1 h.g1.c340 b22 b45
  have b59 : ¬ v 59 := u5x0 (d813 v h) (neg2 b27) (neg2 b50) (neg2 b34) (neg2 b52)
  have b58 : ¬ v 58 := u5x0 (d814 v h) (neg2 b21) (neg2 b47) (neg2 b43) (neg2 b13)
  have b60 : v 60 := u3x2 h.g3.c559 b58 b59
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b16 : v 16 := u2x1 h.g3.c563 (neg2 b60)
  exact u4x4 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16) (neg2 b21)

theorem d816 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 47 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b16 : v 16 := u2x1 h.g3.c563 (neg2 b60)
  have b23 : v 23 := u2x1 h.g3.c566 (neg2 b60)
  have b28 : ¬ v 28 := u4x3 h.g0.c53 (neg2 b2) (neg2 b13) (neg2 b23)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b2) (neg2 b13) (neg2 b16)
  have b26 : v 26 := u3x0 h.g3.c525 b51 b28
  have b19 : v 19 := u3x0 h.g3.c519 (neg2 b47) b21
  exact u4x4 h.g0.c198 (neg2 b16) (neg2 b19) (neg2 b23) (neg2 b26)

theorem d817 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 31 ∨ ¬ v 43 ∨ v 51 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b16 : v 16 := u3x2 h.g3.c564 (neg2 b58) (neg2 b47)
  have b21 : ¬ v 21 := u5x1 (d814 v h) (neg2 b58) (neg2 b47) (neg2 b43) (neg2 b13)
  have b19 : v 19 := u3x0 h.g3.c519 (neg2 b47) b21
  have b18 : v 18 := u3x0 h.g2.c474 (neg2 b47) b21
  have b10 : ¬ v 10 := u4x1 h.g0.c109 (neg2 b3) (neg2 b15) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g0.c108 (neg2 b3) (neg2 b15) (neg2 b18)
  have b14 : v 14 := u3x2 h.g3.c510 b10 (neg2 b44)
  have b66 : ¬ v 66 := u2x0 h.g4.c599 b8
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b64 : ¬ v 64 := u3x0 h.g4.c600 (neg2 b44) b8
  have b26 : v 26 := u3x0 h.g3.c524 b51 (neg2 b50)
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b23 : ¬ v 23 := u4x2 h.g0.c198 (neg2 b16) (neg2 b19) (neg2 b26)
  have b32 : v 32 := u3x2 h.g4.c607 (neg2 b65) (neg2 b52)
  have b27 : v 27 := u3x1 h.g2.c386 b23 (neg2 b50)
  have b30 : ¬ v 30 := u4x2 h.g1.c218 (neg2 b16) (neg2 b18) (neg2 b32)
  have b34 : v 34 := u3x1 h.g2.c395 b30 (neg2 b52)
  have b24 : ¬ v 24 := u4x0 h.g1.c266 (neg2 b27) (neg2 b31) (neg2 b34)
  have b63 : ¬ v 63 := u2x0 h.g3.c584 b24
  have b62 : ¬ v 62 := u3x0 h.g3.c586 (neg2 b50) b24
  have b61 : v 61 := u3x0 h.g3.c577 b62 b63
  have b6 : v 6 := u3x2 h.g3.c582 (neg2 b61) (neg2 b44)
  have b5 : v 5 := u3x2 h.g3.c579 (neg2 b61) (neg2 b43)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d818 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 43 ∨ v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b31 : v 31 := u4x0 (d815 v h) (neg2 b43) b51 b45
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b15 : v 15 := u3x0 h.g1.c328 (neg2 b47) b45
  have b60 : ¬ v 60 := u3x0 (d816 v h) (neg2 b47) b51
  have b58 : ¬ v 58 := u7x0 (d817 v h) (neg2 b15) (neg2 b47) (neg2 b31) (neg2 b43) b51 (neg2 b3)
  have b59 : v 59 := u3x1 h.g3.c559 b58 b60
  have b46 : v 46 := u2x1 h.g3.c576 (neg2 b59)
  have b8 : v 8 := u3x0 h.g2.c464 (neg2 b44) (neg2 b46)
  have b6 : v 6 := u3x0 h.g2.c419 (neg2 b44) (neg2 b46)
  have b18 : ¬ v 18 := u4x3 h.g0.c108 (neg2 b3) (neg2 b8) (neg2 b15)
  have b32 : ¬ v 32 := u4x3 h.g0.c159 (neg2 b6) (neg2 b8) (neg2 b31)
  have b66 : ¬ v 66 := u2x0 h.g4.c602 b18
  have b64 : ¬ v 64 := u3x0 h.g4.c603 (neg2 b47) b18
  have b65 : ¬ v 65 := u3x0 h.g4.c607 (neg2 b52) b32
  exact u3x3 h.g3.c595 b64 b65 b66

theorem d819 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 43 ∨ v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b47 : ¬ v 47 := u4x0 (d818 v h) (neg2 b43) b51 b45
  have b31 : v 31 := u4x0 (d815 v h) (neg2 b43) b51 b45
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b46 : v 46 := u2x1 h.g3.c576 (neg2 b59)
  have b30 : v 30 := u3x2 h.g3.c571 (neg2 b59) (neg2 b52)
  have b8 : v 8 := u3x0 h.g2.c464 (neg2 b44) (neg2 b46)
  have b6 : v 6 := u3x0 h.g2.c419 (neg2 b44) (neg2 b46)
  have b29 : ¬ v 29 := u4x2 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g0.c159 (neg2 b6) (neg2 b8) (neg2 b31)
  have b34 : v 34 := u3x1 h.g1.c350 b29 (neg2 b52)
  have b49 : v 49 := u3x1 h.g2.c479 b32 (neg2 b52)
  have b22 : v 22 := u3x0 h.g1.c337 (neg2 b49) b45
  have b24 : ¬ v 24 := u4x3 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b22)
  have b48 : v 48 := u3x2 h.g2.c424 b24 b47
  have b19 : v 19 := u3x0 h.g3.c515 b51 (neg2 b48)
  have b16 : v 16 := u3x2 h.g3.c565 (neg2 b59) (neg2 b48)
  have b15 : ¬ v 15 := u4x1 (d734 v h) (neg2 b46) (neg2 b19) (neg2 b44)
  have b20 : ¬ v 20 := u4x1 h.g1.c220 (neg2 b16) (neg2 b30) (neg2 b34)
  exact u3x3 h.g1.c331 b15 b20 b45

theorem d820 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 28 ∨ ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u3x2 h.g3.c561 (neg2 b58) (neg2 b43)
  have b23 : v 23 := u3x2 h.g3.c567 (neg2 b58) (neg2 b49)
  exact u4x4 h.g0.c53 (neg2 b2) (neg2 b13) (neg2 b23) (neg2 b28)

theorem d821 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 6 ∨ v 59 ∨ v 47 ∨ ¬ v 43 ∨ ¬ v 13 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u1x0 (d812 v h) 
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b22 : v 22 := u3x0 h.g1.c337 (neg2 b49) b45
  have b24 : ¬ v 24 := u4x3 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b22)
  have b28 : v 28 := u3x2 h.g2.c426 b24 b47
  have b58 : ¬ v 58 := u5x0 (d820 v h) (neg2 b28) (neg2 b49) (neg2 b43) (neg2 b13)
  have b60 : v 60 := u3x2 h.g3.c559 b58 b59
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b23 : v 23 := u2x1 h.g3.c566 (neg2 b60)
  exact u4x4 h.g0.c53 (neg2 b2) (neg2 b13) (neg2 b23) (neg2 b28)

theorem d822 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 43 ∨ v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b59 : ¬ v 59 := u4x0 (d819 v h) (neg2 b43) b51 b45
  have b47 : ¬ v 47 := u4x0 (d818 v h) (neg2 b43) b51 b45
  have b31 : v 31 := u4x0 (d815 v h) (neg2 b43) b51 b45
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b29 : ¬ v 29 := u4x2 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b31)
  have b34 : v 34 := u3x1 h.g1.c350 b29 (neg2 b52)
  have b49 : ¬ v 49 := u7x0 (d821 v h) (neg2 b6) b59 b47 (neg2 b43) (neg2 b13) b45
  have b32 : v 32 := u3x0 h.g2.c479 b49 (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g0.c159 (neg2 b6) (neg2 b31) (neg2 b32)
  have b18 : ¬ v 18 := u4x0 h.g1.c227 (neg2 b20) (neg2 b32) (neg2 b34)
  have b14 : v 14 := u3x2 h.g2.c465 b8 (neg2 b44)
  have b48 : ¬ v 48 := u3x2 h.g2.c470 b18 b49
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b13) (neg2 b6) (neg2 b14)
  exact u3x3 h.g2.c409 b5 (neg2 b43) b48

theorem d823 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 32 ∨ ¬ v 19 ∨ ¬ v 20 ∨ v 47 ∨ ¬ v 31 ∨ v 51 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b29 : v 29 := u3x0 h.g1.c350 b34 (neg2 b52)
  have b30 : v 30 := u3x0 h.g2.c395 b34 (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g0.c150 (neg2 b3) (neg2 b29) (neg2 b32)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  have b26 : v 26 := u3x0 h.g3.c524 b51 (neg2 b50)
  have b23 : ¬ v 23 := u4x0 h.g1.c259 (neg2 b24) (neg2 b30) (neg2 b31)
  have b27 : ¬ v 27 := u4x3 h.g0.c208 (neg2 b19) (neg2 b20) (neg2 b26)
  exact u3x3 h.g2.c386 b23 b27 (neg2 b50)

theorem d824 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 14 ∨ ¬ v 43 ∨ ¬ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b44 : v 44 := u1x0 (d812 v h) 
  have b7 : v 7 := u3x2 h.g3.c597 (neg2 b64) (neg2 b43)
  have b8 : v 8 := u3x2 h.g4.c600 (neg2 b64) (neg2 b44)
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d825 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 48 ∨ ¬ v 20 ∨ v 47 ∨ ¬ v 31 ∨ v 51 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b19 : v 19 := u3x0 h.g3.c515 b51 (neg2 b48)
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b18 : v 18 := u3x2 h.g4.c604 (neg2 b65) (neg2 b48)
  have b32 : v 32 := u3x2 h.g4.c607 (neg2 b65) (neg2 b52)
  have b34 : ¬ v 34 := u4x3 h.g1.c227 (neg2 b18) (neg2 b20) (neg2 b32)
  exact u8x8 (d823 v h) b34 (neg2 b32) (neg2 b19) (neg2 b20) b47 (neg2 b31) b51 (neg2 b3)

theorem d826 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 43 ∨ v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b47 : ¬ v 47 := u4x0 (d818 v h) (neg2 b43) b51 b45
  have b31 : v 31 := u4x0 (d815 v h) (neg2 b43) b51 b45
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b6 : ¬ v 6 := u5x0 (d822 v h) (neg2 b20) (neg2 b43) b51 b45
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b64 : ¬ v 64 := u4x0 (d824 v h) (neg2 b14) (neg2 b43) (neg2 b13)
  have b65 : ¬ v 65 := u7x0 (d825 v h) (neg2 b48) (neg2 b20) b47 (neg2 b31) b51 (neg2 b3)
  have b66 : v 66 := u3x2 h.g3.c595 b64 b65
  have b7 : v 7 := u2x1 h.g3.c596 (neg2 b66)
  have b8 : v 8 := u2x1 h.g4.c599 (neg2 b66)
  exact u4x4 h.g0.c18 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d827 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 43 ∨ v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b20 : ¬ v 20 := u4x0 (d826 v h) (neg2 b43) b51 b45
  have b15 : v 15 := u3x0 h.g1.c331 b20 b45
  have b47 : ¬ v 47 := u4x0 (d818 v h) (neg2 b43) b51 b45
  have b31 : v 31 := u4x0 (d815 v h) (neg2 b43) b51 b45
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b19 : v 19 := u3x0 h.g3.c515 b51 (neg2 b48)
  have b18 : v 18 := u3x0 h.g2.c476 b20 (neg2 b48)
  have b64 : ¬ v 64 := u4x0 (d824 v h) (neg2 b14) (neg2 b43) (neg2 b13)
  have b8 : ¬ v 8 := u4x1 h.g0.c108 (neg2 b3) (neg2 b15) (neg2 b18)
  have b66 : ¬ v 66 := u2x0 h.g4.c599 b8
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  have b26 : v 26 := u3x0 h.g3.c524 b51 (neg2 b50)
  have b32 : v 32 := u3x2 h.g4.c607 (neg2 b65) (neg2 b52)
  have b22 : ¬ v 22 := u4x2 h.g0.c193 (neg2 b15) (neg2 b19) (neg2 b26)
  have b29 : ¬ v 29 := u4x2 h.g1.c213 (neg2 b15) (neg2 b18) (neg2 b32)
  have b27 : v 27 := u3x1 h.g1.c340 b22 b45
  have b34 : v 34 := u3x1 h.g1.c350 b29 (neg2 b52)
  exact u4x4 h.g1.c266 (neg2 b24) (neg2 b27) (neg2 b31) (neg2 b34)

theorem d828 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr z))
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b13 : v 13 := u3x2 h.g3.c498 b9 b51
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b31 : v 31 := u4x0 (d815 v h) (neg2 b43) b51 b45
  have b47 : ¬ v 47 := u4x0 (d818 v h) (neg2 b43) b51 b45
  have b59 : ¬ v 59 := u4x0 (d819 v h) (neg2 b43) b51 b45
  have b6 : v 6 := u4x0 (d827 v h) (neg2 b43) b51 b45
  have b29 : ¬ v 29 := u4x2 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b31)
  have b49 : ¬ v 49 := u7x0 (d821 v h) (neg2 b6) b59 b47 (neg2 b43) (neg2 b13) b45
  have b34 : v 34 := u3x1 h.g1.c350 b29 (neg2 b52)
  have b32 : v 32 := u3x0 h.g2.c479 b49 (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g0.c159 (neg2 b6) (neg2 b31) (neg2 b32)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b24 : v 24 := u3x0 h.g2.c425 b47 (neg2 b50)
  have b22 : ¬ v 22 := u4x2 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b24)
  have b27 : ¬ v 27 := u4x1 h.g1.c266 (neg2 b24) (neg2 b31) (neg2 b34)
  exact u3x3 h.g1.c340 b22 b27 b45

theorem d829 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 52 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g0.c170 (neg2 b3) (neg2 b6) (neg2 b36)
  have b34 : v 34 := u3x1 h.g2.c440 b31 (neg2 b52)
  have b27 : ¬ v 27 := u4x1 h.g1.c257 (neg2 b22) (neg2 b29) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g1.c299 (neg2 b29) (neg2 b34) (neg2 b36)
  have b28 : v 28 := u3x2 h.g2.c432 b24 b27
  have b42 : v 42 := u3x2 h.g2.c450 b38 b41
  exact u4x4 h.g1.c279 (neg2 b22) (neg2 b28) (neg2 b36) (neg2 b42)

theorem d830 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr z)
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b52 : v 52 := u3x2 h.g3.c496 b9 b51
  have b43 : ¬ v 43 := u3x0 (d828 v h) b51 b45
  have b29 : v 29 := u3x0 h.g1.c343 b43 b45
  have b22 : v 22 := u3x0 h.g1.c334 b43 b45
  have b36 : v 36 := u3x0 h.g1.c352 b43 b45
  have b15 : v 15 := u3x0 h.g1.c325 b43 b45
  have b6 : ¬ v 6 := u6x0 (d829 v h) (neg2 b36) (neg2 b22) (neg2 b29) (neg2 b52) (neg2 b3)
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b19 : v 19 := u3x0 h.g3.c515 b51 (neg2 b48)
  have b28 : ¬ v 28 := u4x3 h.g0.c132 (neg2 b3) (neg2 b14) (neg2 b22)
  have b26 : ¬ v 26 := u4x3 h.g0.c193 (neg2 b15) (neg2 b19) (neg2 b22)
  exact u3x3 h.g3.c525 b26 b51 b28

theorem d831 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 43 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr z))
  have b44 : v 44 := u1x0 (d812 v h) 
  have b15 : v 15 := u3x0 h.g1.c325 b43 b45
  have b22 : v 22 := u3x0 h.g1.c334 b43 b45
  have b51 : v 51 := u2x0 (d830 v h) b45
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b46 : ¬ v 46 := u3x2 h.g2.c419 b6 (neg2 b44)
  have b21 : ¬ v 21 := u4x3 h.g0.c111 (neg2 b3) (neg2 b14) (neg2 b15)
  have b35 : ¬ v 35 := u4x3 h.g0.c153 (neg2 b3) (neg2 b14) (neg2 b29)
  have b28 : ¬ v 28 := u4x3 h.g0.c132 (neg2 b3) (neg2 b14) (neg2 b22)
  have b30 : v 30 := u3x0 h.g2.c391 (neg2 b51) b46
  have b31 : v 31 := u3x0 h.g2.c438 (neg2 b51) b35
  have b16 : ¬ v 16 := u4x1 h.g1.c211 (neg2 b15) (neg2 b29) (neg2 b30)
  have b24 : ¬ v 24 := u4x1 h.g1.c254 (neg2 b22) (neg2 b29) (neg2 b31)
  have b47 : ¬ v 47 := u3x1 h.g1.c375 b16 b21
  exact u3x3 h.g2.c426 b24 b47 b28

theorem d832 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr z)
  have b44 : v 44 := u1x0 (d812 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b51 : v 51 := u2x0 (d830 v h) b45
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b22 : v 22 := u3x0 h.g1.c334 b43 b45
  have b36 : v 36 := u3x0 h.g1.c352 b43 b45
  have b6 : v 6 := u3x0 (d831 v h) b43 b45
  have b31 : ¬ v 31 := u4x3 h.g0.c149 (neg2 b3) (neg2 b6) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b22)
  have b52 : ¬ v 52 := u6x4 (d829 v h) (neg2 b6) (neg2 b36) (neg2 b22) (neg2 b29) (neg2 b3)
  have b48 : v 48 := u3x2 h.g2.c436 b31 (neg2 b51)
  have b35 : v 35 := u3x2 h.g2.c438 b31 (neg2 b51)
  have b68 : ¬ v 68 := u2x0 h.g4.c630 b52
  have b10 : v 10 := u3x0 h.g3.c508 (neg2 b44) b52
  have b28 : ¬ v 28 := u4x1 h.g1.c258 (neg2 b22) (neg2 b29) (neg2 b35)
  have b67 : v 67 := u3x0 h.g4.c613 b68 b69
  have b19 : ¬ v 19 := u5x4 (d743 v h) b43 (neg2 b10) (neg2 b48) b45
  have b47 : v 47 := u3x1 h.g2.c426 b24 b28
  exact u3x3 h.g4.c621 (neg2 b67) (neg2 b47) b19

theorem d833 (v : Nat → Prop) (h : Inputs v) : v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected z
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b3 : v 3 := u3x0 h.g1.c319 (neg2 b44) b45
  have b51 : v 51 := u2x0 (d830 v h) b45
  have b29 : v 29 := u3x0 h.g1.c346 (neg2 b51) b45
  have b43 : v 43 := u2x0 (d832 v h) b45
  have b67 : ¬ v 67 := u3x0 h.g4.c615 (neg2 b43) b9
  have b52 : v 52 := u3x2 h.g3.c499 b9 (neg2 b43)
  have b68 : v 68 := u3x1 h.g4.c613 b67 b69
  have b32 : v 32 := u3x0 h.g2.c482 (neg2 b51) (neg2 b52)
  have b31 : v 31 := u3x0 h.g2.c437 (neg2 b51) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g0.c150 (neg2 b3) (neg2 b29) (neg2 b32)
  have b6 : ¬ v 6 := u4x1 h.g0.c149 (neg2 b3) (neg2 b29) (neg2 b31)
  have b66 : ¬ v 66 := u2x0 h.g4.c599 b8
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b64 : ¬ v 64 := u3x0 h.g4.c600 (neg2 b44) b8
  have b63 : ¬ v 63 := u2x0 h.g3.c581 b6
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b61 : ¬ v 61 := u3x0 h.g3.c582 (neg2 b44) b6
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b26 : v 26 := u3x2 h.g4.c625 (neg2 b68) (neg2 b50)
  have b19 : v 19 := u3x2 h.g4.c622 (neg2 b68) (neg2 b48)
  have b62 : v 62 := u3x1 h.g3.c577 b61 b63
  have b18 : v 18 := u3x2 h.g4.c604 (neg2 b65) (neg2 b48)
  have b24 : v 24 := u3x2 h.g3.c586 (neg2 b62) (neg2 b50)
  have b15 : ¬ v 15 := u4x0 h.g1.c213 (neg2 b18) (neg2 b29) (neg2 b32)
  have b22 : ¬ v 22 := u4x0 h.g1.c254 (neg2 b24) (neg2 b29) (neg2 b31)
  have b20 : v 20 := u3x1 h.g1.c331 b15 b45
  have b27 : v 27 := u3x1 h.g1.c340 b22 b45
  exact u4x4 h.g0.c208 (neg2 b19) (neg2 b20) (neg2 b26) (neg2 b27)

theorem d834 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected z)
  have b45 : v 45 := u1x0 (d833 v h) 
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  exact u3x3 h.g4.c616 (neg2 b68) (neg2 b45) b9

theorem d835 (v : Nat → Prop) (h : Inputs v) : v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected z
  have b45 : v 45 := u1x0 (d833 v h) 
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  exact u3x3 h.g3.c497 b9 b51 (neg2 b45)

theorem d836 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected z)
  have b45 : v 45 := u1x0 (d833 v h) 
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  exact u3x3 h.g3.c500 b9 (neg2 b43) (neg2 b45)

theorem d837 (v : Nat → Prop) (h : Inputs v) : v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected z
  have b45 : v 45 := u1x0 (d833 v h) 
  have b9 : ¬ v 9 := u1x0 (d765 v h) 
  exact u3x3 h.g3.c503 b9 b11 (neg2 b45)

theorem d838 (v : Nat → Prop) (h : Inputs v) : v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected z
  have b68 : ¬ v 68 := u1x0 (d834 v h) 
  have b69 : ¬ v 69 := u1x0 (d649 v h) 
  exact u3x3 h.g4.c613 b67 b68 b69

theorem d839 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected z)
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  exact u2x2 h.g3.c557 (neg2 b55) b43

theorem d840 (v : Nat → Prop) (h : Inputs v) : v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected z
  have b67 : v 67 := u1x0 (d838 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  exact u3x3 h.g4.c618 (neg2 b67) (neg2 b44) b10

theorem d841 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 3 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b35 : ¬ v 35 := u4x3 h.g0.c153 (neg2 b3) (neg2 b14) (neg2 b29)
  have b32 : v 32 := u3x0 h.g2.c483 (neg2 b51) b35
  have b8 : ¬ v 8 := u4x1 h.g0.c150 (neg2 b3) (neg2 b29) (neg2 b32)
  have b18 : ¬ v 18 := u4x1 h.g1.c213 (neg2 b15) (neg2 b29) (neg2 b32)
  have b66 : ¬ v 66 := u2x0 h.g4.c599 b8
  have b64 : ¬ v 64 := u3x0 h.g4.c600 (neg2 b44) b8
  have b65 : ¬ v 65 := u3x0 h.g4.c604 (neg2 b48) b18
  exact u3x3 h.g3.c595 b64 b65 b66

theorem d842 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 56 ∨ v 52 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b22 : v 22 := u3x0 h.g1.c335 b43 (neg2 b50)
  have b27 : ¬ v 27 := u5x3 (d678 v h) (neg2 b56) (neg2 b48) (neg2 b20) (neg2 b50)
  have b26 : ¬ v 26 := u4x3 h.g0.c130 (neg2 b3) (neg2 b10) (neg2 b22)
  exact u3x3 h.g3.c529 b26 b27 b52

theorem d843 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b10 : v 10 := u1x0 (d840 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b55 : ¬ v 55 := u1x0 (d839 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b21 : ¬ v 21 := u4x3 h.g0.c111 (neg2 b3) (neg2 b14) (neg2 b15)
  have b19 : ¬ v 19 := u4x3 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15)
  have b20 : v 20 := u3x1 h.g3.c522 b19 b21
  have b29 : ¬ v 29 := u3x0 (d841 v h) (neg2 b3) b6
  have b57 : ¬ v 57 := u2x0 h.g3.c551 b29
  have b52 : ¬ v 52 := u3x2 h.g1.c344 b29 b43
  have b35 : v 35 := u3x2 h.g1.c345 b29 b43
  have b56 : v 56 := u3x1 h.g3.c541 b55 b57
  have b50 : ¬ v 50 := u6x0 (d842 v h) (neg2 b56) b52 (neg2 b20) (neg2 b3) (neg2 b48)
  have b8 : v 8 := u3x0 h.g2.c463 (neg2 b44) b50
  have b32 : v 32 := u3x0 h.g2.c481 (neg2 b51) b50
  exact u4x4 h.g0.c165 (neg2 b8) (neg2 b14) (neg2 b32) (neg2 b35)

theorem d844 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 35 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b44 : v 44 := u1x0 (d812 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b45 : v 45 := u1x0 (d833 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b32 : ¬ v 32 := u4x2 h.g0.c165 (neg2 b8) (neg2 b14) (neg2 b35)
  have b66 : ¬ v 66 := u2x0 h.g4.c605 b32
  have b64 : ¬ v 64 := u3x0 h.g4.c606 (neg2 b51) b32
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b7 : v 7 := u3x2 h.g3.c598 (neg2 b65) (neg2 b45)
  have b18 : v 18 := u3x2 h.g4.c604 (neg2 b65) (neg2 b48)
  have b19 : ¬ v 19 := u4x3 h.g0.c121 (neg2 b8) (neg2 b10) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c123 (neg2 b8) (neg2 b14) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c38 (neg2 b7) (neg2 b11) (neg2 b18)
  exact u3x3 h.g3.c522 b19 b20 b21

theorem d845 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b44 : v 44 := u1x0 (d812 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b45 : v 45 := u1x0 (d833 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b63 : ¬ v 63 := u2x0 h.g3.c581 b6
  have b61 : ¬ v 61 := u3x0 h.g3.c582 (neg2 b44) b6
  have b62 : v 62 := u3x1 h.g3.c577 b61 b63
  have b5 : v 5 := u3x2 h.g3.c580 (neg2 b62) (neg2 b45)
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b52 : ¬ v 52 := u3x2 h.g1.c344 b29 b43
  have b35 : v 35 := u3x2 h.g1.c345 b29 b43
  have b8 : ¬ v 8 := u3x0 (d844 v h) (neg2 b35) b6
  have b66 : ¬ v 66 := u2x0 h.g4.c599 b8
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b64 : ¬ v 64 := u3x0 h.g4.c600 (neg2 b44) b8
  have b22 : v 22 := u3x0 h.g1.c335 b43 (neg2 b50)
  have b24 : v 24 := u3x2 h.g3.c586 (neg2 b62) (neg2 b50)
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b27 : ¬ v 27 := u4x3 h.g0.c56 (neg2 b5) (neg2 b11) (neg2 b24)
  have b7 : v 7 := u3x2 h.g3.c598 (neg2 b65) (neg2 b45)
  have b18 : v 18 := u3x2 h.g4.c604 (neg2 b65) (neg2 b48)
  have b26 : v 26 := u3x0 h.g3.c529 b27 b52
  have b20 : ¬ v 20 := u4x3 h.g0.c38 (neg2 b7) (neg2 b11) (neg2 b18)
  have b19 : ¬ v 19 := u4x1 h.g0.c193 (neg2 b15) (neg2 b22) (neg2 b26)
  exact u3x3 h.g3.c520 b19 b20 b52

theorem d846 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b55 : ¬ v 55 := u1x0 (d839 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b46 : ¬ v 46 := u3x2 h.g2.c419 b6 (neg2 b44)
  have b30 : v 30 := u3x0 h.g2.c391 (neg2 b51) b46
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b29 : v 29 := u2x0 (d845 v h) b6
  have b16 : ¬ v 16 := u4x1 h.g1.c211 (neg2 b15) (neg2 b29) (neg2 b30)
  have b20 : v 20 := u3x1 h.g1.c377 b16 (neg2 b48)
  have b3 : ¬ v 3 := u2x0 (d843 v h) b6
  have b57 : ¬ v 57 := u2x0 h.g3.c542 b3
  have b56 : v 56 := u3x1 h.g3.c541 b55 b57
  have b22 : v 22 := u3x0 h.g1.c335 b43 (neg2 b50)
  have b27 : ¬ v 27 := u5x3 (d678 v h) (neg2 b56) (neg2 b48) (neg2 b20) (neg2 b50)
  have b23 : ¬ v 23 := u4x1 h.g1.c253 (neg2 b22) (neg2 b29) (neg2 b30)
  exact u3x3 h.g2.c386 b23 b27 (neg2 b50)

theorem d847 (v : Nat → Prop) (h : Inputs v) : v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected z
  have b44 : v 44 := u1x0 (d812 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b67 : v 67 := u1x0 (d838 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b48 : v 48 := u3x2 h.g2.c418 b6 (neg2 b44)
  have b14 : v 14 := u3x2 h.g2.c420 b6 (neg2 b44)
  have b46 : ¬ v 46 := u3x2 h.g2.c419 b6 (neg2 b44)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b30 : v 30 := u3x0 h.g2.c391 (neg2 b51) b46
  have b29 : v 29 := u2x0 (d845 v h) b6
  have b50 : ¬ v 50 := u2x0 (d846 v h) b6
  have b32 : v 32 := u3x0 h.g2.c481 (neg2 b51) b50
  have b18 : ¬ v 18 := u4x1 h.g1.c213 (neg2 b15) (neg2 b29) (neg2 b32)
  have b49 : v 49 := u3x1 h.g2.c470 b18 (neg2 b48)
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  have b23 : v 23 := u3x0 h.g2.c382 (neg2 b49) b46
  have b28 : ¬ v 28 := u4x3 h.g0.c146 (neg2 b10) (neg2 b14) (neg2 b26)
  have b22 : ¬ v 22 := u4x0 h.g1.c253 (neg2 b23) (neg2 b29) (neg2 b30)
  exact u3x3 h.g1.c336 b22 b43 b28

theorem d848 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 8 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b51 : v 51 := u1x0 (d835 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b6 : v 6 := u1x0 (d847 v h) 
  have b3 : ¬ v 3 := u4x0 h.g0.c150 (neg2 b8) (neg2 b29) (neg2 b32)
  have b31 : ¬ v 31 := u4x2 h.g0.c159 (neg2 b6) (neg2 b8) (neg2 b32)
  have b14 : v 14 := u3x2 h.g1.c321 b3 (neg2 b44)
  have b35 : v 35 := u3x2 h.g2.c438 b31 (neg2 b51)
  exact u4x4 h.g0.c165 (neg2 b8) (neg2 b14) (neg2 b32) (neg2 b35)

theorem d849 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 48 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b45 : v 45 := u1x0 (d833 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b32 : ¬ v 32 := u3x0 (d848 v h) (neg2 b8) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 h.g4.c605 b32
  have b64 : ¬ v 64 := u3x0 h.g4.c606 (neg2 b51) b32
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b7 : v 7 := u3x2 h.g3.c598 (neg2 b65) (neg2 b45)
  have b18 : v 18 := u3x2 h.g4.c604 (neg2 b65) (neg2 b48)
  have b20 : ¬ v 20 := u4x3 h.g0.c38 (neg2 b7) (neg2 b11) (neg2 b18)
  have b52 : ¬ v 52 := u3x2 h.g2.c482 b32 (neg2 b51)
  have b19 : ¬ v 19 := u4x3 h.g0.c121 (neg2 b8) (neg2 b10) (neg2 b18)
  exact u3x3 h.g3.c520 b19 b20 b52

theorem d850 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b45 : v 45 := u1x0 (d833 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b8 : ¬ v 8 := u3x0 (d849 v h) (neg2 b48) (neg2 b29)
  have b66 : ¬ v 66 := u2x0 h.g4.c599 b8
  have b64 : ¬ v 64 := u3x0 h.g4.c600 (neg2 b44) b8
  have b46 : ¬ v 46 := u3x2 h.g2.c464 b8 (neg2 b44)
  have b65 : v 65 := u3x1 h.g3.c595 b64 b66
  have b30 : v 30 := u3x0 h.g2.c391 (neg2 b51) b46
  have b7 : v 7 := u3x2 h.g3.c598 (neg2 b65) (neg2 b45)
  have b18 : v 18 := u3x2 h.g4.c604 (neg2 b65) (neg2 b48)
  have b16 : ¬ v 16 := u4x1 h.g1.c211 (neg2 b15) (neg2 b29) (neg2 b30)
  have b20 : ¬ v 20 := u4x3 h.g0.c38 (neg2 b7) (neg2 b11) (neg2 b18)
  exact u3x3 h.g1.c377 b16 b20 (neg2 b48)

theorem d851 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected z)
  have b6 : v 6 := u1x0 (d847 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b67 : v 67 := u1x0 (d838 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b48 : ¬ v 48 := u2x0 (d850 v h) (neg2 b29)
  have b31 : v 31 := u3x0 h.g2.c436 (neg2 b51) b48
  have b3 : ¬ v 3 := u4x0 h.g0.c149 (neg2 b6) (neg2 b29) (neg2 b31)
  have b46 : ¬ v 46 := u3x2 h.g1.c320 b3 (neg2 b44)
  have b14 : v 14 := u3x2 h.g1.c321 b3 (neg2 b44)
  have b30 : v 30 := u3x0 h.g2.c391 (neg2 b51) b46
  have b35 : ¬ v 35 := u4x3 h.g0.c162 (neg2 b6) (neg2 b14) (neg2 b31)
  have b32 : v 32 := u3x0 h.g2.c483 (neg2 b51) b35
  have b8 : ¬ v 8 := u3x1 (d848 v h) (neg2 b32) (neg2 b29)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b22 : v 22 := u3x0 h.g1.c335 b43 (neg2 b50)
  have b24 : ¬ v 24 := u4x1 h.g1.c254 (neg2 b22) (neg2 b29) (neg2 b31)
  have b47 : v 47 := u3x1 h.g2.c424 b24 b48
  have b19 : v 19 := u3x2 h.g4.c621 (neg2 b67) (neg2 b47)
  have b16 : v 16 := u3x0 h.g1.c373 (neg2 b47) b46
  have b21 : ¬ v 21 := u4x3 h.g0.c125 (neg2 b10) (neg2 b14) (neg2 b19)
  have b15 : ¬ v 15 := u4x0 h.g1.c211 (neg2 b16) (neg2 b29) (neg2 b30)
  exact u3x3 h.g1.c327 b15 b43 b21

theorem d853 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected z)
  have b29 : ¬ v 29 := u1x0 (d851 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  exact u3x3 h.g1.c344 b29 b43 (neg2 b52)

theorem d854 (v : Nat → Prop) (h : Inputs v) : v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected z
  have b29 : ¬ v 29 := u1x0 (d851 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  exact u3x3 h.g1.c345 b29 b43 b35

theorem d856 (v : Nat → Prop) (h : Inputs v) : v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected z
  have b44 : v 44 := u1x0 (d812 v h) 
  have b35 : v 35 := u1x0 (d854 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b45 : v 45 := u1x0 (d833 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b6 : v 6 := u1x0 (d847 v h) 
  have b14 : v 14 := u3x2 h.g2.c465 b8 (neg2 b44)
  have b50 : v 50 := u3x2 h.g2.c463 b8 (neg2 b44)
  have b31 : ¬ v 31 := u4x2 h.g0.c162 (neg2 b6) (neg2 b14) (neg2 b35)
  have b63 : ¬ v 63 := u2x0 h.g3.c587 b31
  have b61 : ¬ v 61 := u3x0 h.g3.c588 (neg2 b51) b31
  have b62 : v 62 := u3x1 h.g3.c577 b61 b63
  have b5 : v 5 := u3x2 h.g3.c580 (neg2 b62) (neg2 b45)
  have b24 : v 24 := u3x2 h.g3.c586 (neg2 b62) (neg2 b50)
  have b27 : ¬ v 27 := u4x3 h.g0.c56 (neg2 b5) (neg2 b11) (neg2 b24)
  have b26 : ¬ v 26 := u4x3 h.g0.c139 (neg2 b6) (neg2 b10) (neg2 b24)
  exact u3x3 h.g3.c530 b26 b27 (neg2 b50)

theorem d857 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b52 : ¬ v 52 := u1x0 (d853 v h) 
  have b8 : v 8 := u1x0 (d856 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b19 : v 19 := u3x0 h.g3.c520 b20 b52
  have b18 : v 18 := u3x0 h.g2.c476 b20 (neg2 b48)
  exact u4x4 h.g0.c121 (neg2 b8) (neg2 b10) (neg2 b18) (neg2 b19)

theorem d858 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  have b45 : v 45 := u1x0 (d833 v h) 
  have b8 : v 8 := u1x0 (d856 v h) 
  have b35 : v 35 := u1x0 (d854 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b20 : v 20 := u2x0 (d857 v h) (neg2 b48)
  have b15 : v 15 := u3x0 h.g1.c326 b43 (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g0.c108 (neg2 b8) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u4x0 h.g0.c38 (neg2 b11) (neg2 b18) (neg2 b20)
  have b14 : v 14 := u3x2 h.g1.c321 b3 (neg2 b44)
  have b66 : ¬ v 66 := u2x0 h.g3.c596 b7
  have b65 : ¬ v 65 := u3x0 h.g3.c598 (neg2 b45) b7
  have b32 : ¬ v 32 := u4x2 h.g0.c165 (neg2 b8) (neg2 b14) (neg2 b35)
  have b64 : v 64 := u3x0 h.g3.c595 b65 b66
  exact u3x3 h.g4.c606 (neg2 b64) (neg2 b51) b32

theorem d859 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b45 : v 45 := u1x0 (d833 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b20 : v 20 := u2x0 (d857 v h) (neg2 b48)
  have b16 : v 16 := u3x2 h.g3.c565 (neg2 b59) (neg2 b48)
  have b2 : v 2 := u3x2 h.g3.c562 (neg2 b59) (neg2 b45)
  exact u4x4 h.g0.c31 (neg2 b2) (neg2 b11) (neg2 b16) (neg2 b20)

theorem d860 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b67 : v 67 := u1x0 (d838 v h) 
  have b6 : v 6 := u1x0 (d847 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b35 : v 35 := u1x0 (d854 v h) 
  have b18 : ¬ v 18 := u2x0 (d858 v h) (neg2 b48)
  have b47 : ¬ v 47 := u3x1 h.g2.c473 b18 (neg2 b48)
  have b49 : v 49 := u3x1 h.g2.c470 b18 (neg2 b48)
  have b26 : v 26 := u3x2 h.g4.c624 (neg2 b67) (neg2 b49)
  have b24 : ¬ v 24 := u4x2 h.g0.c139 (neg2 b6) (neg2 b10) (neg2 b26)
  have b28 : v 28 := u3x2 h.g2.c426 b24 b47
  have b30 : v 30 := u3x2 h.g3.c570 (neg2 b58) (neg2 b51)
  have b23 : v 23 := u3x2 h.g3.c567 (neg2 b58) (neg2 b49)
  exact u4x4 h.g1.c263 (neg2 b23) (neg2 b28) (neg2 b30) (neg2 b35)

theorem d861 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected z)
  have b11 : v 11 := u1x0 (d837 v h) 
  have b20 : v 20 := u2x0 (d857 v h) (neg2 b48)
  have b59 : ¬ v 59 := u2x0 (d859 v h) (neg2 b48)
  have b58 : ¬ v 58 := u2x0 (d860 v h) (neg2 b48)
  have b60 : v 60 := u3x2 h.g3.c559 b58 b59
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b16 : v 16 := u2x1 h.g3.c563 (neg2 b60)
  exact u4x4 h.g0.c31 (neg2 b2) (neg2 b11) (neg2 b16) (neg2 b20)

theorem d863 (v : Nat → Prop) (h : Inputs v) : v 31 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected z
  have b48 : ¬ v 48 := u1x0 (d861 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  exact u3x3 h.g2.c436 b31 (neg2 b51) b48

theorem d865 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected z)
  have b31 : v 31 := u1x0 (d863 v h) 
  have b6 : v 6 := u1x0 (d847 v h) 
  have b35 : v 35 := u1x0 (d854 v h) 
  exact u4x4 h.g0.c162 (neg2 b6) (neg2 b14) (neg2 b31) (neg2 b35)

theorem d866 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected z)
  have b31 : v 31 := u1x0 (d863 v h) 
  have b8 : v 8 := u1x0 (d856 v h) 
  have b6 : v 6 := u1x0 (d847 v h) 
  exact u4x4 h.g0.c159 (neg2 b6) (neg2 b8) (neg2 b31) (neg2 b32)

theorem d867 (v : Nat → Prop) (h : Inputs v) : v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected z
  have b14 : ¬ v 14 := u1x0 (d865 v h) 
  have b44 : v 44 := u1x0 (d812 v h) 
  exact u3x3 h.g1.c321 b3 (neg2 b44) b14

theorem d869 (v : Nat → Prop) (h : Inputs v) : v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected z
  have b32 : ¬ v 32 := u1x0 (d866 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  exact u3x3 h.g2.c481 b32 (neg2 b51) b50

theorem d871 (v : Nat → Prop) (h : Inputs v) : v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected z
  have b50 : v 50 := u1x0 (d869 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  exact u3x3 h.g1.c335 b22 b43 (neg2 b50)

theorem d873 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected z)
  have b22 : v 22 := u1x0 (d871 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  have b3 : v 3 := u1x0 (d867 v h) 
  exact u4x4 h.g0.c130 (neg2 b3) (neg2 b10) (neg2 b22) (neg2 b26)

theorem d875 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected z)
  have b22 : v 22 := u1x0 (d871 v h) 
  have b3 : v 3 := u1x0 (d867 v h) 
  have b6 : v 6 := u1x0 (d847 v h) 
  exact u4x4 h.g0.c128 (neg2 b3) (neg2 b6) (neg2 b22) (neg2 b24)

theorem d877 (v : Nat → Prop) (h : Inputs v) : v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected z
  have b26 : ¬ v 26 := u1x0 (d873 v h) 
  have b52 : ¬ v 52 := u1x0 (d853 v h) 
  exact u3x3 h.g3.c529 b26 b27 b52

theorem d879 (v : Nat → Prop) (h : Inputs v) : v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected z
  have b24 : ¬ v 24 := u1x0 (d875 v h) 
  have b48 : ¬ v 48 := u1x0 (d861 v h) 
  exact u3x3 h.g2.c424 b24 b47 b48

theorem d884 (v : Nat → Prop) (h : Inputs v) : v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected z
  have b47 : v 47 := u1x0 (d879 v h) 
  have b67 : v 67 := u1x0 (d838 v h) 
  exact u3x3 h.g4.c621 (neg2 b67) (neg2 b47) b19

theorem d887 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected z)
  have b19 : v 19 := u1x0 (d884 v h) 
  have b3 : v 3 := u1x0 (d867 v h) 
  have b10 : v 10 := u1x0 (d840 v h) 
  exact u4x4 h.g0.c109 (neg2 b3) (neg2 b10) (neg2 b15) (neg2 b19)

theorem d889 (v : Nat → Prop) (h : Inputs v) : v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected z
  have b15 : ¬ v 15 := u1x0 (d887 v h) 
  have b43 : ¬ v 43 := u1x0 (d836 v h) 
  exact u3x3 h.g1.c327 b15 b43 b21

theorem d890 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected z)
  have b27 : v 27 := u1x0 (d877 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b2 : v 2 := u2x1 h.g3.c560 (neg2 b60)
  have b23 : v 23 := u2x1 h.g3.c566 (neg2 b60)
  exact u4x4 h.g0.c52 (neg2 b2) (neg2 b11) (neg2 b23) (neg2 b27)

theorem d891 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected z)
  have b47 : v 47 := u1x0 (d879 v h) 
  have b51 : v 51 := u1x0 (d835 v h) 
  have b21 : v 21 := u1x0 (d889 v h) 
  have b35 : v 35 := u1x0 (d854 v h) 
  have b16 : v 16 := u3x2 h.g3.c564 (neg2 b58) (neg2 b47)
  have b30 : v 30 := u3x2 h.g3.c570 (neg2 b58) (neg2 b51)
  exact u4x4 h.g1.c221 (neg2 b16) (neg2 b21) (neg2 b30) (neg2 b35)

theorem d892 (v : Nat → Prop) (h : Inputs v) : v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected z
  have b58 : ¬ v 58 := u1x0 (d891 v h) 
  have b60 : ¬ v 60 := u1x0 (d890 v h) 
  exact u3x3 h.g3.c559 b58 b59 b60

theorem d894 (v : Nat → Prop) (h : Inputs v) : v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected z
  have b59 : v 59 := u1x0 (d892 v h) 
  have b50 : v 50 := u1x0 (d869 v h) 
  exact u3x3 h.g3.c568 (neg2 b59) (neg2 b50) b23

theorem d895 (v : Nat → Prop) (h : Inputs v) : v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected z
  have b59 : v 59 := u1x0 (d892 v h) 
  have b45 : v 45 := u1x0 (d833 v h) 
  exact u3x3 h.g3.c562 (neg2 b59) (neg2 b45) b2

theorem d897 (v : Nat → Prop) (h : Inputs v) : False := by
  have b23 : v 23 := u1x0 (d894 v h) 
  have b2 : v 2 := u1x0 (d895 v h) 
  have b11 : v 11 := u1x0 (d837 v h) 
  have b27 : v 27 := u1x0 (d877 v h) 
  exact u4x4 h.g0.c52 (neg2 b2) (neg2 b11) (neg2 b23) (neg2 b27)

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d897 v h
end Cached8101.FiveSixSeven
