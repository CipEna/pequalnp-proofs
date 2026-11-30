import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup43

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d18672 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 37 ∨ ¬ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c551 (neg2 b36) (neg2 b37) (neg2 b52) (neg2 b53)

theorem d18673 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c541 (neg2 b34) (neg2 b36) (neg2 b50) (neg2 b52)

theorem d18674 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 23 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d18675 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d18678 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 14 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36) (neg2 b39)

theorem d18679 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d18680 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 44 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c525 (neg2 b36) (neg2 b39) (neg2 b44) (neg2 b47)

theorem d18681 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c507 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d18682 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c513 (neg2 b34) (neg2 b36) (neg2 b42) (neg2 b44)

theorem d18683 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 20 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d18684 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g5.c429 (neg2 b26) (neg2 b28) (neg2 b34) (neg2 b36)

theorem d18685 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 34 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b34) (neg2 b36)

theorem d18686 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr z)
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 h.g28.c2433 (neg2 b476) (neg2 b66) b32

theorem d18688 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 37 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c523 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d18689 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 44 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b44) (neg2 b46)

theorem d18691 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g26.c2303 (neg2 b444) (neg2 b62) b20

theorem d18692 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g31.c2682 (neg2 b540) (neg2 b62) b7

theorem d18693 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g23.c2051 (neg2 b373) (neg2 b62) b7

theorem d18695 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b568 : v 568 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g34.c2979 (neg2 b568) (neg2 b62) b7

theorem d18696 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b564 : v 564 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g33.c2929 (neg2 b564) (neg2 b62) b52

theorem d18697 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b572 : v 572 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g34.c3020 (neg2 b572) (neg2 b62) b8

theorem d18698 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g31.c2723 (neg2 b544) (neg2 b62) b8

theorem d18699 (v : Nat → Prop) (h : Inputs v) : ¬ v 600 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b600 : v 600 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g37.c3317 (neg2 b600) (neg2 b62) b8

theorem d18700 (v : Nat → Prop) (h : Inputs v) : ¬ v 620 ∨ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b620 : v 620 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g39.c3523 (neg2 b620) (neg2 b62) b52

theorem d18701 (v : Nat → Prop) (h : Inputs v) : ¬ v 588 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b588 : v 588 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g36.c3184 (neg2 b588) (neg2 b62) b44

theorem d18702 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b616 : v 616 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g39.c3481 (neg2 b616) (neg2 b62) b44

theorem d18703 (v : Nat → Prop) (h : Inputs v) : ¬ v 560 ∨ v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b560 : v 560 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g33.c2887 (neg2 b560) (neg2 b62) b44

theorem d18704 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g32.c2764 (neg2 b548) (neg2 b62) b20

theorem d18705 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g35.c3061 (neg2 b576) (neg2 b62) b20

theorem d18706 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b604 : v 604 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g38.c3358 (neg2 b604) (neg2 b62) b20

theorem d18707 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 ∨ v 52 := by
  apply Classical.byContradiction
  intro rejected
  have b592 : v 592 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr z)
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u3x3 h.g36.c3226 (neg2 b592) (neg2 b62) b52

theorem d18708 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 h.g28.c2432 (neg2 b476) (neg2 b65) b31

theorem d18709 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 h.g28.c2431 (neg2 b476) (neg2 b64) b30

theorem d18710 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 375 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u4x4 h.g40.c3643 (neg2 b69) (neg2 b207) (neg2 b375) (neg2 b476)

theorem d18712 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 52 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52) (neg2 b54)

theorem d18713 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 20 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d18714 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 h.g27.c2429 (neg2 b476) (neg2 b61) b27

theorem d18715 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33) (neg2 b36)

theorem d18717 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d18718 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 243 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u4x4 h.g42.c3928 (neg2 b208) (neg2 b243) (neg2 b476) (neg2 b507)

theorem d18719 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 207 ∨ ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u4x4 h.g41.c3762 (neg2 b137) (neg2 b207) (neg2 b413) (neg2 b476)

theorem d18721 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 17 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d18722 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 37 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36) (neg2 b37)

theorem d18723 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36) (neg2 b40)

theorem d18724 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g5.c423 (neg2 b25) (neg2 b28) (neg2 b33) (neg2 b36)

theorem d18725 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 35 ∨ ¬ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g5.c434 (neg2 b27) (neg2 b28) (neg2 b35) (neg2 b36)

theorem d18726 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr z)
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 h.g27.c2430 (neg2 b476) (neg2 b63) b29

theorem d18727 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 52 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g6.c554 (neg2 b36) (neg2 b40) (neg2 b52) (neg2 b56)

theorem d18728 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 8 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g3.c246 (neg2 b8) (neg2 b16) (neg2 b36) (neg2 b40)

theorem d18729 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 7 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36) (neg2 b37)

theorem d18731 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 8 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u4x4 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d18733 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 364 ∨ v 580 ∨ ¬ v 94 ∨ ¬ v 86 ∨ v 361 ∨ v 313 ∨ v 316 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d18735 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 7 ∨ v 214 ∨ v 213 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u6x6 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b213 b7

theorem d18738 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 19 ∨ v 443 ∨ v 292 ∨ v 289 ∨ ¬ v 93 ∨ v 337 ∨ v 6 ∨ v 444 ∨ v 340 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d18740 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 313 ∨ v 31 ∨ v 583 ∨ v 361 ∨ ¬ v 95 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u10x10 (d5699 v h) b31 b313 b361 (neg2 b476) (neg2 b95) (neg2 b101) (neg2 b87) b360 b312 b583

theorem d18741 (v : Nat → Prop) (h : Inputs v) : v 339 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ ¬ v 102 ∨ v 35 ∨ v 443 ∨ v 19 ∨ v 444 ∨ v 291 := by
  apply Classical.byContradiction
  intro rejected
  have b339 : ¬ v 339 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d18742 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 339 ∨ v 444 ∨ v 19 ∨ v 292 ∨ v 291 ∨ v 340 ∨ v 289 ∨ v 443 ∨ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d18745 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 339 ∨ v 291 ∨ v 444 ∨ v 6 ∨ v 443 ∨ ¬ v 102 ∨ v 19 ∨ v 337 ∨ v 289 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u12x12 (d6264 v h) (neg2 b72) b339 b291 (neg2 b102) b444 b337 b289 b35 (neg2 b86) b443 b6 b19

theorem d18746 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 340 ∨ v 444 ∨ v 19 ∨ v 292 ∨ ¬ v 85 ∨ ¬ v 93 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u10x10 (d6357 v h) (neg2 b78) b444 b292 b340 (neg2 b93) (neg2 b85) b336 b288 b6 b19

theorem d18747 (v : Nat → Prop) (h : Inputs v) : v 304 ∨ ¬ v 95 ∨ v 301 ∨ v 349 ∨ v 37 ∨ v 21 ∨ v 352 ∨ v 508 ∨ ¬ v 86 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b304 : ¬ v 304 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u12x12 (d6903 v h) (neg2 b95) b508 b304 b352 b21 b349 b301 (neg2 b86) b348 b300 b507 b37

theorem d18748 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 86 ∨ v 337 ∨ v 443 ∨ v 444 ∨ v 289 ∨ ¬ v 94 ∨ v 19 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u11x11 (d6446 v h) (neg2 b100) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27

theorem d18749 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 102 ∨ v 443 ∨ v 289 ∨ v 19 ∨ ¬ v 94 ∨ v 444 ∨ v 337 ∨ v 27 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  exact u12x12 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19 b27

theorem d18751 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 35 ∨ v 443 ∨ v 444 ∨ ¬ v 102 ∨ v 339 ∨ v 291 ∨ v 289 ∨ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u11x11 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444

theorem d18752 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 301 ∨ v 349 ∨ v 507 ∨ v 303 ∨ v 351 ∨ v 352 ∨ v 304 ∨ v 508 ∨ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u12x12 (d6878 v h) (neg2 b88) b507 b351 b303 b349 b301 b304 b352 b508 b348 b300 b37

theorem d18754 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 4 ∨ ¬ v 94 ∨ v 334 ∨ v 286 ∨ ¬ v 78 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u9x9 (d5824 v h) (neg2 b87) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26

theorem d18756 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u9x9 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3) (neg2 b36)

theorem d18757 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 339 ∨ v 289 ∨ v 444 ∨ v 291 ∨ v 27 ∨ v 337 ∨ ¬ v 101 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d18758 (v : Nat → Prop) (h : Inputs v) : v 292 ∨ v 340 ∨ ¬ v 79 ∨ ¬ v 86 ∨ v 339 ∨ v 291 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b292 : ¬ v 292 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u9x9 (d10521 v h) (neg2 b79) b336 (neg2 b86) b19 b340 b292 b288 b291 b339

theorem d18759 (v : Nat → Prop) (h : Inputs v) : v 292 ∨ v 340 ∨ v 443 ∨ v 337 ∨ ¬ v 94 ∨ v 27 ∨ v 19 ∨ v 444 ∨ ¬ v 86 ∨ v 289 := by
  apply Classical.byContradiction
  intro rejected
  have b292 : ¬ v 292 := fun z => rejected (Or.inl z)
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  exact u12x12 (d6284 v h) (neg2 b94) b292 b340 b444 b336 b288 b289 b337 (neg2 b86) b443 b19 b27

theorem d18760 (v : Nat → Prop) (h : Inputs v) : v 301 ∨ v 303 ∨ v 349 ∨ v 507 ∨ v 508 ∨ ¬ v 86 ∨ v 21 ∨ v 352 ∨ v 351 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b301 : ¬ v 301 := fun z => rejected (Or.inl z)
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d18761 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 81 ∨ v 247 ∨ v 252 ∨ v 9 ∨ v 95 ∨ v 10 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u9x9 (d6796 v h) b81 b247 b252 b95 (neg2 b62) (neg2 b7) b10 b9 (neg2 b8)

theorem d18763 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 39 ∨ v 576 ∨ v 316 ∨ v 361 ∨ v 364 ∨ v 575 ∨ v 313 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  exact u11x11 (d6337 v h) (neg2 b88) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575

theorem d18764 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 93 ∨ v 19 ∨ v 340 ∨ v 292 ∨ v 6 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  exact u9x9 (d10522 v h) b6 b288 (neg2 b93) b19 (neg2 b79) b336 b340 b292 (neg2 b85)

theorem d18765 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 208 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444 (neg2 b173)

theorem d18766 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ v 612 ∨ v 444 ∨ ¬ v 102 ∨ ¬ v 24 ∨ ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 377 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u10x10 (d7191 v h) (neg2 b36) (neg2 b24) (neg2 b19) b443 (neg2 b20) b508 (neg2 b102) b612 (neg2 b377) b444

theorem d18768 (v : Nat → Prop) (h : Inputs v) : v 425 ∨ v 426 ∨ ¬ v 378 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b425 : ¬ v 425 := fun z => rejected (Or.inl z)
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426 b425

theorem d18769 (v : Nat → Prop) (h : Inputs v) : v 457 ∨ v 458 ∨ v 20 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b457 : ¬ v 457 := fun z => rejected (Or.inl z)
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d9933 v h) (neg2 b62) (neg2 b378) b20 b457 b458

theorem d18770 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr z))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u4x4 (d10472 v h) b3 (neg2 b72) b68 b69

theorem d18775 (v : Nat → Prop) (h : Inputs v) : v 249 ∨ v 9 ∨ v 247 ∨ v 248 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b249 : ¬ v 249 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9880 v h) b81 (neg2 b57) b248 b249 b9 b247

theorem d18776 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 249 ∨ v 247 ∨ v 248 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9881 v h) (neg2 b58) (neg2 b57) b248 b249 b9 b247

theorem d18779 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 303 ∨ v 301 ∨ v 21 ∨ ¬ v 86 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u7x7 (d10040 v h) b21 (neg2 b86) (neg2 b299) b301 b300 b303 b304

theorem d18780 (v : Nat → Prop) (h : Inputs v) : v 257 ∨ v 81 ∨ v 21 ∨ v 258 ∨ v 259 := by
  apply Classical.byContradiction
  intro rejected
  have b257 : ¬ v 257 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d18781 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 257 ∨ v 259 ∨ v 21 ∨ v 258 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u6x6 (d9889 v h) (neg2 b79) (neg2 b73) b259 b21 b257 b258

theorem d18782 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ v 81 ∨ v 10 ∨ v 254 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d18787 (v : Nat → Prop) (h : Inputs v) : v 325 ∨ ¬ v 323 ∨ v 17 ∨ ¬ v 86 ∨ v 327 ∨ v 328 := by
  apply Classical.byContradiction
  intro rejected
  have b325 : ¬ v 325 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  exact u7x7 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327 (neg2 b323)

theorem d18788 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 277 ∨ v 280 ∨ v 279 ∨ v 3 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  exact u7x7 (d10011 v h) b3 (neg2 b85) b280 b277 b276 b279 (neg2 b275)

theorem d18789 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 85 ∨ v 10 ∨ v 304 ∨ v 303 ∨ v 301 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u7x7 (d10037 v h) b10 (neg2 b85) (neg2 b299) b301 b300 b303 b304

theorem d18790 (v : Nat → Prop) (h : Inputs v) : v 325 ∨ v 328 ∨ v 3 ∨ ¬ v 323 ∨ ¬ v 85 ∨ v 327 := by
  apply Classical.byContradiction
  intro rejected
  have b325 : ¬ v 325 := fun z => rejected (Or.inl z)
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  exact u7x7 (d10068 v h) b3 (neg2 b85) b328 b325 b324 b327 (neg2 b323)

theorem d18792 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 85 ∨ v 351 ∨ v 349 ∨ v 352 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  exact u7x7 (d10095 v h) b10 (neg2 b85) b352 (neg2 b347) b349 b351 b348

theorem d18793 (v : Nat → Prop) (h : Inputs v) : v 264 ∨ v 81 ∨ v 263 ∨ v 262 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b264 : ¬ v 264 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u6x6 (d9893 v h) b81 (neg2 b74) b264 b262 b29 b263

theorem d18794 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 274 ∨ v 272 ∨ v 273 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : v 77 := u1x0 (d17293 v h) 
  exact u6x6 (d9900 v h) b81 (neg2 b77) b273 b272 b53 b274

theorem d18795 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b102 : ¬ v 102 := fun z => rejected (Or.inr z)
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d18796 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 21 ∨ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr z))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u5x5 (d10006 v h) (neg2 b100) b21 b243 b242 b241

theorem d18797 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr z))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u4x4 (d10312 v h) (neg2 b243) b208 b207 b206

theorem d18798 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 208 ∨ v 20 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d10322 v h) (neg2 b100) b20 b208 b207 b206

theorem d18801 (v : Nat → Prop) (h : Inputs v) : v 394 ∨ v 393 ∨ ¬ v 378 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b394 : ¬ v 394 := fun z => rejected (Or.inl z)
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d9719 v h) (neg2 b62) (neg2 b378) b393 b394 b7

theorem d18802 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 310 ∨ v 307 ∨ ¬ v 92 ∨ v 12 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  exact u6x6 (d10047 v h) b12 (neg2 b92) b310 (neg2 b305) b307 b306

theorem d18803 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 614 ∨ ¬ v 7 ∨ ¬ v 359 := by
  apply Classical.byContradiction
  intro rejected
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u5x5 (d9192 v h) (neg2 b359) (neg2 b614) (neg2 b36) (neg2 b7) (neg2 b542)

theorem d18804 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 283 ∨ v 4 ∨ ¬ v 85 ∨ v 286 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u7x7 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b283 b282 b285

theorem d18805 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 331 ∨ ¬ v 329 ∨ v 4 ∨ v 334 ∨ v 333 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  exact u7x7 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b333 b330

theorem d18806 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u4x4 (d10396 v h) (neg2 b62) b68 b69 b70

theorem d18807 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 68 ∨ v 70 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u5x5 (d10405 v h) (neg2 b74) b25 b68 b69 b70

theorem d18811 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 53 ∨ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr z))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u5x5 (d10002 v h) (neg2 b104) b53 b243 b242 b241

theorem d18813 (v : Nat → Prop) (h : Inputs v) : v 325 ∨ ¬ v 323 ∨ v 327 ∨ v 33 ∨ v 328 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b325 : ¬ v 325 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  exact u7x7 (d10066 v h) b33 (neg2 b88) b328 b325 b324 b327 (neg2 b323)

theorem d18814 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 323 ∨ v 328 ∨ v 327 ∨ v 325 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  exact u7x7 (d10067 v h) (neg2 b87) b25 b328 b325 b324 b327 (neg2 b323)

theorem d18816 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 323 ∨ v 325 ∨ v 328 ∨ v 327 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  exact u6x6 (d10063 v h) b90 b328 b325 b324 b327 (neg2 b323)

theorem d18817 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 329 ∨ v 333 ∨ v 334 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  exact u6x6 (d10070 v h) b90 b334 b331 (neg2 b329) b333 b330

theorem d18818 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 90 ∨ v 339 ∨ v 340 ∨ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  exact u6x6 (d10077 v h) b90 b340 b337 (neg2 b335) b339 b336

theorem d18820 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 347 ∨ v 352 ∨ v 351 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d18823 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 26 ∨ ¬ v 329 ∨ v 334 ∨ v 331 ∨ v 333 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  exact u7x7 (d10072 v h) (neg2 b87) b26 b334 b331 (neg2 b329) b333 b330

theorem d18824 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 329 ∨ ¬ v 84 ∨ v 333 ∨ v 334 ∨ v 331 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  exact u7x7 (d10073 v h) (neg2 b84) b2 b334 b331 (neg2 b329) b333 b330

theorem d18825 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 333 ∨ v 331 ∨ v 18 ∨ ¬ v 86 ∨ v 334 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  exact u7x7 (d10074 v h) (neg2 b86) b18 b334 b331 (neg2 b329) b333 b330

theorem d18827 (v : Nat → Prop) (h : Inputs v) : v 331 ∨ ¬ v 88 ∨ v 334 ∨ v 333 ∨ ¬ v 329 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b331 : ¬ v 331 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  exact u7x7 (d10076 v h) (neg2 b88) b34 b334 b331 (neg2 b329) b333 b330

theorem d18830 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 411 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d10422 v h) (neg2 b62) b8 b414 b413 b411

theorem d18831 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr z)
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d18838 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 138 ∨ v 34 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u5x5 (d10393 v h) b34 (neg2 b75) b137 b136 b138

theorem d18839 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 310 ∨ v 307 ∨ ¬ v 94 ∨ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  exact u6x6 (d10043 v h) b30 (neg2 b94) b310 (neg2 b305) b307 b306

theorem d18840 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 358 ∨ v 355 ∨ v 30 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  exact u6x6 (d10099 v h) b30 (neg2 b94) b354 b355 (neg2 b353) b358

theorem d18841 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 78 ∨ v 154 ∨ v 152 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d18844 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 29 ∨ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr z))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d18845 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 103 ∨ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr z))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u5x5 (d10003 v h) (neg2 b103) b45 b243 b242 b241

theorem d18846 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 9 ∨ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr z))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u5x5 (d10004 v h) (neg2 b98) b9 b243 b242 b241

theorem d18847 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 243 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr z))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u5x5 (d10005 v h) (neg2 b99) b10 b243 b242 b241

theorem d18848 (v : Nat → Prop) (h : Inputs v) : v 147 ∨ v 78 ∨ v 148 ∨ v 149 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b147 : ¬ v 147 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u6x6 (d9812 v h) b78 (neg2 b73) b149 b147 b148 b18

theorem d18849 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 157 ∨ v 158 ∨ v 34 ∨ v 159 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d18852 (v : Nat → Prop) (h : Inputs v) : v 316 ∨ ¬ v 311 ∨ v 23 ∨ v 313 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b316 : ¬ v 316 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  exact u6x6 (d10053 v h) b23 (neg2 b86) b316 b312 b313 (neg2 b311)

theorem d18853 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 292 ∨ v 291 ∨ ¬ v 84 ∨ v 289 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u7x7 (d10023 v h) b5 (neg2 b84) b292 b291 b289 b288 (neg2 b287)

theorem d18855 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 367 ∨ ¬ v 88 ∨ v 369 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  exact u6x6 (d10118 v h) b40 (neg2 b88) (neg2 b365) b367 b366 b369

theorem d18856 (v : Nat → Prop) (h : Inputs v) : v 319 ∨ ¬ v 317 ∨ v 40 ∨ v 321 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b319 : ¬ v 319 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  exact u6x6 (d10062 v h) b40 (neg2 b88) (neg2 b317) b318 b319 b321

theorem d18857 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 89 ∨ v 283 ∨ v 285 ∨ v 286 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u6x6 (d10014 v h) b89 (neg2 b281) b286 b283 b282 b285

theorem d18858 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 87 ∨ v 285 ∨ v 283 ∨ v 26 ∨ v 286 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u7x7 (d10016 v h) (neg2 b87) b26 (neg2 b281) b286 b283 b282 b285

theorem d18859 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 2 ∨ ¬ v 84 ∨ v 285 ∨ v 286 ∨ v 283 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u7x7 (d10017 v h) (neg2 b84) b2 (neg2 b281) b286 b283 b282 b285

theorem d18860 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 86 ∨ v 286 ∨ v 18 ∨ v 283 ∨ v 285 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u7x7 (d10018 v h) (neg2 b86) b18 (neg2 b281) b286 b283 b282 b285

theorem d18863 (v : Nat → Prop) (h : Inputs v) : v 218 ∨ v 217 ∨ v 8 ∨ v 219 := by
  apply Classical.byContradiction
  intro rejected
  have b218 : ¬ v 218 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d18864 (v : Nat → Prop) (h : Inputs v) : v 224 ∨ v 223 ∨ v 222 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b224 : ¬ v 224 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u6x6 (d9864 v h) b80 (neg2 b73) b224 b223 b20 b222

theorem d18865 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 233 ∨ v 234 ∨ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  exact u6x6 (d9872 v h) b80 (neg2 b76) b233 b234 b44 b232

theorem d18866 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 238 ∨ v 237 ∨ v 239 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  exact u6x6 (d9876 v h) b80 (neg2 b77) b52 b238 b237 b239

theorem d18867 (v : Nat → Prop) (h : Inputs v) : v 218 ∨ v 217 ∨ v 219 ∨ ¬ v 78 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b218 : ¬ v 218 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u6x6 (d9861 v h) (neg2 b78) (neg2 b72) b218 b219 b8 b217

theorem d18868 (v : Nat → Prop) (h : Inputs v) : v 213 ∨ v 7 ∨ v 214 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : ¬ v 213 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9856 v h) b80 (neg2 b57) b7 b213 b212 b214

theorem d18869 (v : Nat → Prop) (h : Inputs v) : v 213 ∨ v 7 ∨ ¬ v 58 ∨ v 214 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b213 : ¬ v 213 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212 b214

theorem d18871 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 311 ∨ v 313 ∨ v 316 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  exact u5x5 (d10049 v h) b89 b316 b312 b313 (neg2 b311)

theorem d18872 (v : Nat → Prop) (h : Inputs v) : v 316 ∨ ¬ v 311 ∨ v 313 ∨ v 14 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b316 : ¬ v 316 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  exact u6x6 (d10051 v h) b14 (neg2 b85) b316 b312 b313 (neg2 b311)

theorem d18873 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 316 ∨ v 313 ∨ v 31 ∨ ¬ v 311 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  exact u6x6 (d10052 v h) (neg2 b87) b31 b316 b312 b313 (neg2 b311)

theorem d18874 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 55 ∨ ¬ v 311 ∨ v 316 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  exact u6x6 (d10054 v h) b55 (neg2 b90) b316 b312 b313 (neg2 b311)

theorem d18876 (v : Nat → Prop) (h : Inputs v) : v 147 ∨ v 148 ∨ v 18 ∨ v 149 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b147 : ¬ v 147 := fun z => rejected (Or.inl z)
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u6x6 (d9813 v h) (neg2 b79) (neg2 b73) b149 b147 b148 b18

theorem d18878 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 310 ∨ v 22 ∨ v 307 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  exact u6x6 (d10044 v h) b22 (neg2 b93) b310 (neg2 b305) b307 b306

theorem d18879 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 358 ∨ v 22 ∨ v 355 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  exact u6x6 (d10100 v h) b22 (neg2 b93) b354 b355 (neg2 b353) b358

theorem d18880 (v : Nat → Prop) (h : Inputs v) : v 112 ∨ v 114 ∨ v 113 ∨ v 58 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b112 : ¬ v 112 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u6x6 (d9788 v h) b58 (neg2 b73) b114 b113 b17 b112

theorem d18882 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 275 ∨ v 277 ∨ v 279 ∨ v 280 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  exact u6x6 (d10007 v h) b89 b280 b277 b276 b279 (neg2 b275)

theorem d18883 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 89 ∨ v 291 ∨ v 292 ∨ v 289 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u6x6 (d10021 v h) b89 b292 b291 b289 b288 (neg2 b287)

theorem d18884 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 89 ∨ v 303 ∨ v 301 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u6x6 (d10035 v h) b89 (neg2 b299) b301 b300 b303 b304

theorem d18885 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 317 ∨ v 319 ∨ v 321 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  exact u5x5 (d10056 v h) b89 (neg2 b317) b318 b319 b321

theorem d18889 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 358 ∨ v 355 ∨ ¬ v 95 ∨ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  exact u6x6 (d10102 v h) b38 (neg2 b95) b354 b355 (neg2 b353) b358

theorem d18891 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 92 ∨ v 358 ∨ v 12 ∨ v 355 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  exact u6x6 (d10104 v h) b12 (neg2 b92) b354 b355 (neg2 b353) b358

theorem d18892 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ v 184 ∨ v 182 ∨ v 79 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b183 : ¬ v 183 := fun z => rejected (Or.inl z)
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u6x6 (d9836 v h) b79 (neg2 b72) b184 b183 b182 b6

theorem d18893 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 183 ∨ v 184 ∨ v 6 ∨ v 182 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u6x6 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b182 b6

theorem d18896 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 369 ∨ v 24 ∨ v 367 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  exact u6x6 (d10116 v h) b24 (neg2 b86) (neg2 b365) b367 b366 b369

theorem d18901 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ v 179 ∨ v 5 ∨ v 177 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : ¬ v 178 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d18902 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ v 179 ∨ ¬ v 58 ∨ v 5 ∨ v 177 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : ¬ v 178 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5 b178

theorem d18903 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 187 ∨ v 79 ∨ v 27 ∨ v 188 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d18904 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ v 35 ∨ v 194 ∨ v 192 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : ¬ v 193 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d18905 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 198 ∨ v 197 ∨ v 199 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : v 76 := u1x0 (d17277 v h) 
  exact u6x6 (d9848 v h) b79 (neg2 b76) b198 b199 b197 b43

theorem d18906 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 203 ∨ v 204 ∨ v 202 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : v 77 := u1x0 (d17293 v h) 
  exact u6x6 (d9852 v h) b79 (neg2 b77) b203 b204 b202 b51

theorem d18907 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 193 ∨ v 35 ∨ v 192 ∨ v 194 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u6x6 (d9845 v h) (neg2 b81) (neg2 b75) b193 b194 b35 b192

theorem d18909 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 18 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u4x4 (d10470 v h) (neg2 b73) b18 b137 b136

theorem d18910 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 68 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr z))
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u4x4 (d10471 v h) (neg2 b73) b17 b68 b69

theorem d18911 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 292 ∨ v 289 ∨ v 19 ∨ v 291 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u7x7 (d10024 v h) b19 (neg2 b86) b292 b291 b289 b288 (neg2 b287)

theorem d18912 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 291 ∨ v 6 ∨ v 292 ∨ v 289 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u7x7 (d10025 v h) b6 (neg2 b85) b292 b291 b289 b288 (neg2 b287)

theorem d18915 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 352 ∨ ¬ v 84 ∨ v 349 ∨ v 9 ∨ v 351 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  exact u7x7 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b351 b348

theorem d18916 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 87 ∨ v 29 ∨ v 352 ∨ v 349 ∨ v 351 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  exact u7x7 (d10096 v h) (neg2 b87) b29 b352 (neg2 b347) b349 b351 b348

theorem d18917 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 351 ∨ v 21 ∨ ¬ v 86 ∨ v 352 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  exact u7x7 (d10097 v h) b21 (neg2 b86) b352 (neg2 b347) b349 b351 b348

theorem d18919 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 319 ∨ v 321 ∨ v 24 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  exact u6x6 (d10060 v h) b24 (neg2 b86) (neg2 b317) b318 b319 b321

theorem d18920 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 304 ∨ v 9 ∨ v 303 ∨ v 301 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u7x7 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b303 b304

theorem d18921 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 87 ∨ v 301 ∨ v 29 ∨ v 303 ∨ v 304 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  exact u7x7 (d10038 v h) (neg2 b87) b29 (neg2 b299) b301 b300 b303 b304

theorem d18924 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 310 ∨ v 38 ∨ v 307 ∨ ¬ v 95 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  exact u6x6 (d10048 v h) b38 (neg2 b95) b310 (neg2 b305) b307 b306

theorem d18925 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 364 ∨ v 13 ∨ v 361 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  exact u6x6 (d10106 v h) b13 (neg2 b84) b364 (neg2 b359) b361 b360

theorem d18926 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 364 ∨ v 14 ∨ v 361 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  exact u6x6 (d10107 v h) b14 (neg2 b85) b364 (neg2 b359) b361 b360

theorem d18928 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 364 ∨ v 23 ∨ v 361 ∨ ¬ v 86 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  exact u6x6 (d10110 v h) b23 (neg2 b86) b364 (neg2 b359) b361 b360

theorem d18930 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr z))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u4x4 (d10309 v h) b101 b208 b207 b206

theorem d18934 (v : Nat → Prop) (h : Inputs v) : v 458 ∨ v 457 ∨ v 20 ∨ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b458 : ¬ v 458 := fun z => rejected (Or.inl z)
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d9935 v h) (neg2 b62) b377 b20 b457 b458

theorem d18936 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ ¬ v 81 ∨ v 159 ∨ v 34 ∨ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u6x6 (d9821 v h) (neg2 b81) (neg2 b75) b158 b159 b157 b34

theorem d18937 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 78 ∨ v 143 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9808 v h) b78 (neg2 b57) b144 b143 b2 b142

theorem d18938 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 143 ∨ ¬ v 58 ∨ v 144 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u6x6 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2 b142

theorem d18939 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr z)
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u3x3 (d9049 v h) (neg2 b207) b27 (neg2 b74)

theorem d18940 (v : Nat → Prop) (h : Inputs v) : v 117 ∨ v 25 ∨ v 118 ∨ v 119 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b117 : ¬ v 117 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u6x6 (d9793 v h) b58 (neg2 b74) b119 b117 b25 b118

theorem d18942 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 277 ∨ ¬ v 84 ∨ v 279 ∨ v 280 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  exact u7x7 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279 (neg2 b275)

theorem d18943 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 275 ∨ v 277 ∨ v 25 ∨ v 280 ∨ v 279 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  exact u7x7 (d10010 v h) (neg2 b87) b25 b280 b277 b276 b279 (neg2 b275)

theorem d18944 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 88 ∨ v 279 ∨ v 280 ∨ v 277 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  exact u7x7 (d10012 v h) b33 (neg2 b88) b280 b277 b276 b279 (neg2 b275)

theorem d18945 (v : Nat → Prop) (h : Inputs v) : v 109 ∨ v 107 ∨ v 108 ∨ v 3 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b109 : ¬ v 109 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d18947 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ ¬ v 78 ∨ v 10 ∨ v 253 ∨ v 254 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u6x6 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252 b253

theorem d18961 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 138 ∨ v 136 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : v 76 := u1x0 (d17277 v h) 
  exact u5x5 (d10392 v h) b42 (neg2 b76) b137 b136 b138

theorem d18962 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 138 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u4x4 (d10378 v h) (neg2 b62) b137 b136 b138

theorem d18963 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 103 ∨ v 207 ∨ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d10314 v h) b44 (neg2 b103) b208 b207 b206

theorem d18964 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 104 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d10315 v h) b52 (neg2 b104) b208 b207 b206

theorem d18965 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 8 ∨ v 207 ∨ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d10320 v h) (neg2 b99) b8 b208 b207 b206

theorem d18966 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 7 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d10323 v h) (neg2 b98) b7 b208 b207 b206

theorem d18967 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d10324 v h) (neg2 b476) (neg2 b507) b208 b207 b206

theorem d18974 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 33 ∨ v 124 ∨ v 58 ∨ v 123 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u6x6 (d9796 v h) b58 (neg2 b75) b124 b33 b123 b122

theorem d18981 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 243 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u3x3 (d11002 v h) (neg2 b243) (neg2 b138) b206

theorem d18985 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 365 ∨ ¬ v 382 ∨ v 588 ∨ ¬ v 287 ∨ v 24 ∨ v 292 ∨ v 89 ∨ v 587 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u10x10 (d10680 v h) b48 b292 b24 b89 (neg2 b365) b288 (neg2 b382) b588 b587 (neg2 b287)

theorem d18994 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 50 ∨ ¬ v 85 ∨ v 619 ∨ v 4 ∨ v 355 ∨ v 620 ∨ v 543 ∨ v 544 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  exact u12x12 (d11120 v h) (neg2 b281) b592 b620 b544 b543 b50 b619 b4 (neg2 b85) b354 b591 b355

theorem d18996 (v : Nat → Prop) (h : Inputs v) : v 550 ∨ ¬ v 287 ∨ v 19 ∨ v 548 ∨ v 578 ∨ v 576 ∨ v 547 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : ¬ v 550 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d19000 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 99 ∨ v 8 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d11095 v h) b8 b207 (neg2 b92) (neg2 b99) b206

theorem d19006 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 66 ∨ ¬ v 576 ∨ ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u5x5 (d10645 v h) (neg2 b576) (neg2 b32) (neg2 b66) (neg2 b28) (neg2 b62)

theorem d19019 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 548 ∨ v 21 ∨ v 443 ∨ v 547 ∨ v 444 ∨ v 575 ∨ v 576 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u10x10 (d13452 v h) (neg2 b347) b548 b576 b547 b443 b575 b21 b444 b19 (neg2 b75)

theorem d19024 (v : Nat → Prop) (h : Inputs v) : v 509 ∨ v 4 ∨ v 508 ∨ v 612 ∨ ¬ v 378 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 34 ∨ v 544 ∨ v 8 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : ¬ v 509 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u12x12 (d12964 v h) (neg2 b378) b507 b509 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)

theorem d19048 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 78 ∨ v 285 ∨ v 286 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  exact u7x7 (d12166 v h) (neg2 b78) b286 b4 b285 b414 (neg2 b85) b282

theorem d19054 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u5x5 (d11657 v h) (neg2 b207) (neg2 b69) (neg2 b74) (neg2 b137) (neg2 b3)

theorem d19059 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 94 ∨ ¬ v 3 ∨ v 217 ∨ v 20 ∨ ¬ v 17 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u10x10 (d13491 v h) b94 b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222

theorem d19060 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 63 ∨ ¬ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d12489 v h) (neg2 b63) (neg2 b444) (neg2 b26) (neg2 b476) (neg2 b18)

theorem d19061 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 4 ∨ v 411 ∨ v 507 ∨ v 543 ∨ v 10 ∨ ¬ v 85 ∨ v 508 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d13573 v h) b411 (neg2 b63) b508 b8 b10 (neg2 b62) b543 b507 b4 (neg2 b85)

theorem d19073 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 (d13544 v h) (neg2 b612) (neg2 b508) (neg2 b476)

theorem d19083 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 94 ∨ ¬ v 18 ∨ v 20 ∨ ¬ v 2 ∨ v 212 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u10x10 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d19084 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 2 ∨ v 222 ∨ v 101 ∨ v 212 ∨ ¬ v 18 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u10x10 (d13562 v h) b101 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d19088 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 3 ∨ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr z))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u4x4 (d12064 v h) b3 (neg2 b85) b68 (neg2 b72)

theorem d19099 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ ¬ v 5 ∨ v 81 ∨ ¬ v 2 ∨ v 247 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 17 ∨ v 252 ∨ v 257 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u14x14 (d13550 v h) b102 b81 (neg2 b73) (neg2 b72) (neg2 b57) (neg2 b3) b252 (neg2 b17) (neg2 b18) b257 (neg2 b6) (neg2 b5) (neg2 b2) b247

theorem d19100 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 20 ∨ v 81 ∨ v 222 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 247 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b193 : v 193 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u11x11 (d13542 v h) (neg2 b193) b9 b81 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b247

theorem d19103 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 35 ∨ v 189 ∨ ¬ v 33 ∨ v 194 ∨ v 27 ∨ v 86 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u10x10 (d12050 v h) b86 b35 b27 (neg2 b25) (neg2 b75) (neg2 b74) b79 (neg2 b33) b194 b189

theorem d19105 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 94 ∨ v 337 ∨ v 443 ∨ v 444 ∨ v 289 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  exact u11x11 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)

theorem d19115 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 277 ∨ ¬ v 2 ∨ ¬ v 69 ∨ v 279 ∨ v 280 ∨ ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  exact u8x8 (d12104 v h) (neg2 b275) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277

theorem d19117 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 325 ∨ ¬ v 69 ∨ v 327 ∨ ¬ v 137 ∨ v 328 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  exact u7x7 (d12103 v h) (neg2 b323) (neg2 b137) b327 (neg2 b69) b328 b324 b325

theorem d19123 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ ¬ v 21 ∨ v 123 ∨ v 17 ∨ v 113 ∨ ¬ v 20 ∨ ¬ v 35 ∨ v 118 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  exact u15x15 (d13431 v h) b98 b58 b17 (neg2 b20) (neg2 b21) b113 (neg2 b27) (neg2 b35) (neg2 b29) b118 (neg2 b36) b123 (neg2 b75) (neg2 b74) (neg2 b73)

theorem d19124 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 13 ∨ v 81 ∨ ¬ v 21 ∨ v 267 ∨ v 269 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u1x0 (d17277 v h) 
  exact u9x9 (d13435 v h) (neg2 b42) (neg2 b13) (neg2 b18) b81 (neg2 b21) b267 (neg2 b2) b269 (neg2 b76)

theorem d19130 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 78 ∨ v 148 ∨ v 26 ∨ v 153 ∨ v 99 ∨ ¬ v 29 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d19156 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 86 ∨ v 20 ∨ v 547 ∨ v 19 ∨ v 575 ∨ v 508 ∨ v 444 ∨ v 507 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u12x12 (d13453 v h) b20 b547 b508 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)

theorem d19164 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 16 ∨ v 79 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 3 ∨ v 202 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u1x0 (d17293 v h) 
  exact u9x9 (d11946 v h) (neg2 b49) (neg2 b39) (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b6) b202 b79 (neg2 b77)

theorem d19172 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 22 ∨ ¬ v 18 ∨ v 163 ∨ ¬ v 17 ∨ v 78 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u1x0 (d17277 v h) 
  exact u8x8 (d11720 v h) (neg2 b41) b164 b163 b78 (neg2 b22) (neg2 b18) (neg2 b17) (neg2 b76)

theorem d19197 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr z)
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u3x3 (d12793 v h) (neg2 b207) b20 (neg2 b75)

theorem d19207 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 85 ∨ ¬ v 379 ∨ v 10 ∨ v 4 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u7x7 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 (neg2 b299) b4 (neg2 b85)

theorem d19217 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 208 ∨ v 207 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b298 : v 298 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u5x5 (d12388 v h) (neg2 b298) b208 b207 b242 (neg2 b69)

theorem d19218 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 208 ∨ v 207 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b346 : v 346 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u5x5 (d12661 v h) (neg2 b346) b207 b208 b242 (neg2 b69)

theorem d19219 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 173 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d12066 v h) (neg2 b507) (neg2 b173) b206 b208 b207

theorem d19220 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 173 ∨ v 208 ∨ v 207 := by
  apply Classical.byContradiction
  intro rejected
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  exact u5x5 (d12120 v h) (neg2 b475) (neg2 b173) b206 b208 b207

theorem d19223 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 102 ∨ v 207 ∨ v 208 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b304 : v 304 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  exact u7x7 (d12715 v h) (neg2 b304) b207 (neg2 b36) b208 (neg2 b102) b242 (neg2 b69)

theorem d19224 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 411 ∨ v 8 ∨ v 444 ∨ v 576 ∨ ¬ v 93 ∨ v 18 ∨ v 443 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u10x10 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18

theorem d19226 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ v 78 ∨ v 159 ∨ v 154 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u10x10 (d12062 v h) b85 (neg2 b17) (neg2 b25) (neg2 b75) (neg2 b73) (neg2 b74) b78 (neg2 b33) b159 b154

theorem d19228 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 14 ∨ ¬ v 3 ∨ ¬ v 27 ∨ v 79 ∨ v 192 ∨ v 194 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u9x9 (d13052 v h) (neg2 b33) (neg2 b14) b79 (neg2 b25) (neg2 b27) (neg2 b3) b192 b194 (neg2 b75)

theorem d19245 (v : Nat → Prop) (h : Inputs v) : v 252 ∨ ¬ v 138 ∨ ¬ v 9 ∨ v 81 ∨ ¬ v 15 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : ¬ v 252 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  exact u7x7 (d12614 v h) (neg2 b5) b252 b81 (neg2 b9) (neg2 b15) (neg2 b138) (neg2 b72)

theorem d19270 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 351 ∨ v 507 ∨ v 303 ∨ v 301 ∨ v 349 ∨ v 508 ∨ v 352 ∨ v 304 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u11x11 (d14848 v h) b10 b304 b508 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)

theorem d19273 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 375 ∨ v 33 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 381 ∨ ¬ v 93 ∨ v 443 ∨ v 508 ∨ v 575 ∨ v 59 ∨ v 576 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u14x14 (d15616 v h) b21 (neg2 b20) (neg2 b375) (neg2 b36) (neg2 b299) (neg2 b93) b443 b575 (neg2 b381) b576 b444 b508 b33 b59

theorem d19287 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 21 ∨ ¬ v 376 ∨ v 443 ∨ ¬ v 18 ∨ ¬ v 20 ∨ v 444 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u9x9 (d13809 v h) (neg2 b36) b444 b63 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)

theorem d19288 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 21 ∨ ¬ v 376 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 444 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)

theorem d19291 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 243 ∨ ¬ v 20 ∨ v 4 ∨ ¬ v 61 ∨ v 34 ∨ v 18 ∨ v 10 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u10x10 (d14437 v h) b243 b4 b34 (neg2 b36) b10 b18 (neg2 b61) (neg2 b20) b92 (neg2 b69)

theorem d19297 (v : Nat → Prop) (h : Inputs v) : v 425 ∨ ¬ v 33 ∨ v 508 ∨ v 18 ∨ ¬ v 3 ∨ ¬ v 58 ∨ v 60 ∨ ¬ v 20 ∨ v 444 ∨ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b425 : ¬ v 425 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u11x11 (d15813 v h) (neg2 b58) b508 (neg2 b36) b8 (neg2 b3) (neg2 b20) b444 b425 b60 (neg2 b33) b18

theorem d19298 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ ¬ v 3 ∨ v 60 ∨ ¬ v 378 ∨ ¬ v 35 ∨ ¬ v 33 ∨ v 8 ∨ ¬ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u9x9 (d15843 v h) (neg2 b35) b281 (neg2 b36) (neg2 b3) (neg2 b377) b8 b60 (neg2 b378) (neg2 b33)

theorem d19300 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u3x3 (d14842 v h) (neg2 b476) (neg2 b17) (neg2 b69)

theorem d19364 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 25 ∨ ¬ v 17 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d14797 v h) (neg2 b63) (neg2 b444) (neg2 b476) (neg2 b25) (neg2 b17)

theorem d19373 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 508 ∨ ¬ v 6 ∨ v 8 ∨ ¬ v 137 ∨ v 373 ∨ v 507 ∨ ¬ v 27 ∨ v 4 ∨ ¬ v 379 ∨ ¬ v 29 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  exact u13x13 (d13855 v h) (neg2 b29) b373 b508 (neg2 b379) (neg2 b27) (neg2 b62) b507 b8 b4 (neg2 b137) (neg2 b5) (neg2 b6) (neg2 b69)

theorem d19375 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 49 ∨ v 349 ∨ ¬ v 347 ∨ v 620 ∨ v 592 ∨ v 564 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  exact u8x8 (d15901 v h) (neg2 b275) b564 b592 b620 (neg2 b347) b349 b49 b348

theorem d19378 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 612 ∨ ¬ v 576 ∨ v 213 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 212 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u9x9 (d14383 v h) (neg2 b576) (neg2 b2) (neg2 b13) b80 (neg2 b612) b213 (neg2 b36) (neg2 b18) b212

theorem d19383 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d14913 v h) (neg2 b64) (neg2 b29) (neg2 b444) (neg2 b21) (neg2 b476)

theorem d19384 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 21 ∨ v 18 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u5x5 (d15138 v h) (neg2 b21) (neg2 b476) b33 b18 (neg2 b69)

theorem d19389 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 544 ∨ v 148 ∨ ¬ v 29 ∨ v 149 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : v 544 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u7x7 (d14994 v h) (neg2 b544) b149 (neg2 b29) (neg2 b21) (neg2 b476) b18 b148

theorem d19394 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 27 ∨ v 78 ∨ v 92 ∨ v 148 ∨ v 18 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b99 : ¬ v 99 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  exact u14x14 (d14611 v h) b99 b78 (neg2 b75) (neg2 b74) (neg2 b73) (neg2 b35) (neg2 b29) (neg2 b36) (neg2 b27) (neg2 b21) b18 (neg2 b20) b92 b148

theorem d19418 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 60 ∨ v 6 ∨ ¬ v 378 ∨ v 8 ∨ ¬ v 377 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : ¬ v 281 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  exact u8x8 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60

theorem d19450 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 2 ∨ v 212 ∨ ¬ v 20 ∨ v 213 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u8x8 (d14226 v h) (neg2 b2) b213 (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80 b212

theorem d19451 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 18 ∨ v 248 ∨ v 247 ∨ ¬ v 24 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  exact u8x8 (d14326 v h) (neg2 b2) b81 (neg2 b24) (neg2 b21) (neg2 b57) b248 (neg2 b18) b247

theorem d19465 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 61 ∨ v 374 ∨ v 375 ∨ ¬ v 508 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  exact u7x7 (d14473 v h) (neg2 b508) b374 b375 (neg2 b411) b373 (neg2 b476) (neg2 b61)

theorem d19467 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 41 ∨ v 560 ∨ ¬ v 275 ∨ v 277 ∨ v 616 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  exact u8x8 (d15787 v h) (neg2 b323) b560 b616 b588 (neg2 b275) b277 b41 b276

theorem d19468 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 323 ∨ v 612 ∨ v 33 ∨ v 584 := by
  apply Classical.byContradiction
  intro rejected
  have b405 : v 405 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  exact u6x6 (d15328 v h) (neg2 b405) b612 b584 (neg2 b323) (neg2 b75) b33

end Cached8101.AsymSevenEight
