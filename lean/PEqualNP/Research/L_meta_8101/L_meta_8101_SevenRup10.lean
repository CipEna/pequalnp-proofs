import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup09

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11581 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 57 ∨ v 55 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c717 (neg2 b78) b1 b55 (neg2 b57) b7

theorem d11582 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 57 ∨ v 7 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c726 (neg2 b78) b1 (neg2 b50) (neg2 b57) b7

theorem d11584 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 62 ∨ v 7 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c732 (neg2 b78) b1 b5 b62 b7

theorem d11586 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 62 ∨ ¬ v 78 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c723 (neg2 b78) b1 (neg2 b50) b62 b7

theorem d11587 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 78 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c720 (neg2 b78) b1 b55 b6 b7

theorem d11588 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 64 ∨ v 36 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4958 (neg2 b64) b1 b77 b36 (neg2 b85)

theorem d11589 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 85 ∨ v 84 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4952 (neg2 b64) b1 b77 b84 (neg2 b85)

theorem d11590 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 36 ∨ v 43 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4959 (neg2 b64) b1 b77 b36 b43

theorem d11591 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 78 ∨ v 77 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4955 (neg2 b64) b1 b77 (neg2 b78) (neg2 b85)

theorem d11592 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 77 ∨ v 43 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4956 (neg2 b64) b1 b77 (neg2 b78) b43

theorem d11595 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 64 ∨ v 77 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4957 (neg2 b64) b1 b77 b36 b91

theorem d11596 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 91 ∨ ¬ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4954 (neg2 b64) b1 b77 (neg2 b78) b91

theorem d11600 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 64 ∨ v 84 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4953 (neg2 b64) b1 b77 b84 b43

theorem d11605 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 64 ∨ v 77 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4951 (neg2 b64) b1 b77 b84 b91

theorem d11607 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 42 ∨ v 54 ∨ v 36 ∨ v 68 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u7x7 (d9403 v h) (neg2 b55) b54 b68 b1 b42 b36 (neg2 b85)

theorem d11610 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 64 ∨ v 54 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c524 (neg2 b71) b1 b54 b61 (neg2 b64)

theorem d11611 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 54 ∨ ¬ v 64 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c530 (neg2 b71) b1 b54 b6 (neg2 b64)

theorem d11612 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 68 ∨ v 61 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c523 (neg2 b71) b1 b54 b61 b68

theorem d11613 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 71 ∨ v 7 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c525 (neg2 b71) b1 b54 b61 b7

theorem d11614 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 61 ∨ v 5 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c543 (neg2 b71) b1 b5 b61 b7

theorem d11615 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 61 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c534 (neg2 b71) b1 (neg2 b50) b61 b7

theorem d11616 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 68 ∨ v 61 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c532 (neg2 b71) b1 (neg2 b50) b61 b68

theorem d11617 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 68 ∨ v 61 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c541 (neg2 b71) b1 b5 b61 b68

theorem d11621 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 89 ∨ v 5 ∨ ¬ v 85 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u6x6 (d9145 v h) (neg2 b89) b78 b5 b1 b36 (neg2 b85)

theorem d11623 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 57 ∨ ¬ v 85 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4781 (neg2 b57) b1 b29 b83 (neg2 b85)

theorem d11624 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 57 ∨ v 29 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4780 (neg2 b57) b1 b29 b83 b90

theorem d11625 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 90 ∨ v 29 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4786 (neg2 b57) b1 b29 b36 b90

theorem d11627 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 71 ∨ v 54 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c528 (neg2 b71) b1 b54 (neg2 b57) b7

theorem d11628 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 71 ∨ v 7 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c537 (neg2 b71) b1 (neg2 b50) (neg2 b57) b7

theorem d11629 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 71 ∨ v 90 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4777 (neg2 b57) b1 (neg2 b71) b36 b90

theorem d11630 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 57 ∨ ¬ v 71 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4771 (neg2 b57) b1 (neg2 b71) b83 b90

theorem d11632 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 57 ∨ ¬ v 71 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b83 b43

theorem d11633 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 57 ∨ v 43 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4779 (neg2 b57) b1 (neg2 b71) b36 b43

theorem d11634 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 71 ∨ v 68 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g5.c544 (neg2 b71) b1 b5 (neg2 b57) b68

theorem d11636 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 57 ∨ ¬ v 85 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4769 (neg2 b57) b1 b76 b36 (neg2 b85)

theorem d11637 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ v 83 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4762 (neg2 b57) b1 b76 b83 b90

theorem d11638 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ ¬ v 78 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4767 (neg2 b57) b1 b76 (neg2 b78) b43

theorem d11639 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ v 83 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4764 (neg2 b57) b1 b76 b83 b43

theorem d11640 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ v 43 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4770 (neg2 b57) b1 b76 b36 b43

theorem d11641 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 57 ∨ ¬ v 78 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4765 (neg2 b57) b1 b76 (neg2 b78) b90

theorem d11642 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ v 83 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4763 (neg2 b57) b1 b76 b83 (neg2 b85)

theorem d11643 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 57 ∨ v 36 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4768 (neg2 b57) b1 b76 b36 b90

theorem d11645 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 71 ∨ v 68 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c526 (neg2 b71) b1 b54 (neg2 b57) b68

theorem d11646 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 71 ∨ v 5 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g5.c546 (neg2 b71) b1 b5 (neg2 b57) b7

theorem d11647 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 76 ∨ ¬ v 85 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4766 (neg2 b57) b1 b76 (neg2 b78) (neg2 b85)

theorem d11650 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ ¬ v 78 ∨ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c716 (neg2 b78) b1 b55 (neg2 b57) (neg2 b64)

theorem d11651 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 5 ∨ v 7 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c924 (neg2 b85) b1 b5 (neg2 b57) b7

theorem d11652 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 78 ∨ v 5 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c735 (neg2 b78) b1 b5 (neg2 b57) b7

theorem d11653 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ v 5 ∨ ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g5.c545 (neg2 b71) b1 b5 (neg2 b57) (neg2 b64)

theorem d11654 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 71 ∨ ¬ v 64 ∨ v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c527 (neg2 b71) b1 b54 (neg2 b57) (neg2 b64)

theorem d11655 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 69 ∨ ¬ v 78 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c724 (neg2 b78) b1 (neg2 b50) (neg2 b57) b69

theorem d11656 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 69 ∨ v 5 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57) b69

theorem d11658 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 5 ∨ ¬ v 85 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c922 (neg2 b85) b1 b5 (neg2 b57) b70

theorem d11659 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 54 ∨ v 68 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c529 (neg2 b71) b1 b54 b6 b68

theorem d11660 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 71 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c531 (neg2 b71) b1 b54 b6 b7

theorem d11662 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 6 ∨ ¬ v 85 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c916 (neg2 b85) b1 (neg2 b50) b6 b70

theorem d11663 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ ¬ v 85 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c925 (neg2 b85) b1 b5 b6 b70

theorem d11665 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 5 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c736 (neg2 b78) b1 b5 b6 b69

theorem d11666 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 6 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c727 (neg2 b78) b1 (neg2 b50) b6 b69

theorem d11667 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 55 ∨ v 5 ∨ ¬ v 76 ∨ v 6 ∨ v 71 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u8x8 (d9345 v h) b6 b5 (neg2 b50) b55 b1 b69 (neg2 b76) b71

theorem d11668 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 68 ∨ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g5.c547 (neg2 b71) b1 b5 b6 b68

theorem d11672 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 6 ∨ v 5 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c926 (neg2 b85) b1 b5 b6 (neg2 b64)

theorem d11673 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 78 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c738 (neg2 b78) b1 b5 b6 b7

theorem d11674 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 78 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c729 (neg2 b78) b1 (neg2 b50) b6 b7

theorem d11675 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 64 ∨ v 55 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c719 (neg2 b78) b1 b55 b6 (neg2 b64)

theorem d11676 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 64 ∨ v 6 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c728 (neg2 b78) b1 (neg2 b50) b6 (neg2 b64)

theorem d11677 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 64 ∨ v 5 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c737 (neg2 b78) b1 b5 b6 (neg2 b64)

theorem d11683 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 68 ∨ ¬ v 50 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6 b68

theorem d11686 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 50 ∨ v 89 ∨ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4573 (neg2 b50) b1 b75 b82 b89

theorem d11692 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 85 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u4x4 (d9511 v h) b1 (neg2 b71) b36 (neg2 b85)

theorem d11695 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 71 ∨ v 43 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4965 (neg2 b64) b1 (neg2 b71) (neg2 b78) b43

theorem d11696 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 36 ∨ v 43 ∨ ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4968 (neg2 b64) b1 (neg2 b71) b36 b43

theorem d11697 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 36 ∨ v 43 ∨ ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4590 (neg2 b50) b1 (neg2 b71) b36 b43

theorem d11698 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 82 ∨ ¬ v 71 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4584 (neg2 b50) b1 (neg2 b71) b82 b43

theorem d11699 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 71 ∨ v 84 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4962 (neg2 b64) b1 (neg2 b71) b84 b43

theorem d11700 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 71 ∨ v 36 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4966 (neg2 b64) b1 (neg2 b71) b36 b91

theorem d11701 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 71 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c540 (neg2 b71) b1 (neg2 b50) b6 b7

theorem d11702 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 64 ∨ v 84 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4960 (neg2 b64) b1 (neg2 b71) b84 b91

theorem d11703 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4961 (neg2 b64) b1 (neg2 b71) b84 (neg2 b85)

theorem d11708 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 91 ∨ ¬ v 71 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4963 (neg2 b64) b1 (neg2 b71) (neg2 b78) b91

theorem d11709 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 91 ∨ v 36 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4975 (neg2 b64) b1 b29 b36 b91

theorem d11710 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 64 ∨ v 29 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4969 (neg2 b64) b1 b29 b84 b91

theorem d11711 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 91 ∨ ¬ v 78 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4972 (neg2 b64) b1 b29 (neg2 b78) b91

theorem d11712 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 29 ∨ v 84 ∨ ¬ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4970 (neg2 b64) b1 b29 b84 (neg2 b85)

theorem d11713 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 78 ∨ ¬ v 85 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4973 (neg2 b64) b1 b29 (neg2 b78) (neg2 b85)

theorem d11715 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 50 ∨ v 29 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4597 (neg2 b50) b1 b29 b36 b89

theorem d11716 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 50 ∨ v 82 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4591 (neg2 b50) b1 b29 b82 b89

theorem d11717 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 29 ∨ v 82 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4592 (neg2 b50) b1 b29 b82 (neg2 b85)

theorem d11718 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 78 ∨ v 90 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4783 (neg2 b57) b1 b29 (neg2 b78) b90

theorem d11719 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 50 ∨ ¬ v 85 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4580 (neg2 b50) b1 b75 b36 (neg2 b85)

theorem d11720 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 75 ∨ ¬ v 78 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4578 (neg2 b50) b1 b75 (neg2 b78) b43

theorem d11721 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 50 ∨ v 43 ∨ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4575 (neg2 b50) b1 b75 b82 b43

theorem d11722 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 75 ∨ v 43 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4581 (neg2 b50) b1 b75 b36 b43

theorem d11724 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 50 ∨ ¬ v 85 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4577 (neg2 b50) b1 b75 (neg2 b78) (neg2 b85)

theorem d11727 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 62 ∨ ¬ v 78 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c722 (neg2 b78) b1 (neg2 b50) b62 (neg2 b64)

theorem d11729 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 64 ∨ ¬ v 50 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c539 (neg2 b71) b1 (neg2 b50) b6 (neg2 b64)

theorem d11731 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 50 ∨ v 89 ∨ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4582 (neg2 b50) b1 (neg2 b71) b82 b89

theorem d11732 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 50 ∨ v 89 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4588 (neg2 b50) b1 (neg2 b71) b36 b89

theorem d11733 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 50 ∨ v 89 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4585 (neg2 b50) b1 (neg2 b71) (neg2 b78) b89

theorem d11734 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 64 ∨ v 5 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g4.c542 (neg2 b71) b1 b5 b61 (neg2 b64)

theorem d11735 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 64 ∨ v 5 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g5.c548 (neg2 b71) b1 b5 b6 (neg2 b64)

theorem d11737 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 62 ∨ v 5 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c731 (neg2 b78) b1 b5 b62 (neg2 b64)

theorem d11739 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ ¬ v 85 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c923 (neg2 b85) b1 b5 (neg2 b57) (neg2 b64)

theorem d11740 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ ¬ v 78 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c734 (neg2 b78) b1 b5 (neg2 b57) (neg2 b64)

theorem d11741 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 50 ∨ v 89 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4579 (neg2 b50) b1 b75 b36 b89

theorem d11742 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 50 ∨ v 89 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4576 (neg2 b50) b1 b75 (neg2 b78) b89

theorem d11753 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 49 ∨ v 33 ∨ v 43 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b77 : v 77 := u5x2 h.g31.c5113 (neg2 b70) b43 b84 b91
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  exact u5x5 h.g25.c4277 (neg2 b77) b49 b54 b61 (neg2 b70)

theorem d11754 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 5 ∨ ¬ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 33 ∨ v 43 ∨ v 41 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u6x0 (d11753 v h) b49 b33 b43 b34 (neg2 b70)
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  exact u5x5 h.g26.c4469 (neg2 b84) b49 b55 (neg2 b63) (neg2 b70)

theorem d11756 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 89 ∨ ¬ v 43 ∨ v 40 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b62 : ¬ v 62 := u4x2 h.g22.c3946 (neg2 b89) b40 b70
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b5 : v 5 := u4x3 (d11584 v h) (neg2 b78) b62 b7
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b71 : v 71 := u4x1 h.g42.c7575 b6 (neg2 b83) b48
  have b56 : ¬ v 56 := u4x2 h.g26.c4455 (neg2 b83) b48 b49
  have b47 : v 47 := u5x2 h.g26.c4458 (neg2 b83) b48 b62 b49
  have b90 : ¬ v 90 := u4x0 h.g8.c1044 b6 b56 b7
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u7x7 (d10705 v h) b35 b90 (neg2 b54) b7 b29 (neg2 b71) b49

theorem d11757 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 43 ∨ v 40 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b70 : v 70 := u10x0 (d11756 v h) (neg2 b89) (neg2 b43) b40 (neg2 b33) b35 b48 b7 b49 (neg2 b34)
  have b47 : v 47 := u4x0 (d10375 v h) b49 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b76 : ¬ v 76 := u4x2 h.g45.c8040 (neg2 b70) b48 b84
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b62 : ¬ v 62 := u4x0 h.g40.c7334 b40 b76 (neg2 b89)
  exact u5x5 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b62 b35

theorem d11758 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 89 ∨ ¬ v 43 ∨ ¬ v 33 ∨ v 84 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u4x0 (d10375 v h) b49 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  exact u4x4 h.g28.c4705 (neg2 b54) b29 b36 b89

theorem d11759 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 89 ∨ ¬ v 43 ∨ ¬ v 33 ∨ ¬ v 78 ∨ v 35 ∨ v 48 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b29 : v 29 := u4x1 h.g28.c4702 (neg2 b54) (neg2 b78) b89
  have b47 : v 47 := u4x1 h.g26.c4437 (neg2 b82) b48 b49
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d11760 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 70 ∨ v 89 ∨ ¬ v 33 ∨ ¬ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b5 : v 5 := u9x8 (d10482 v h) (neg2 b78) (neg2 b41) b70 b35 (neg2 b42) b49 b36 b29
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  exact u6x6 (d10777 v h) b89 b7 b6 b29 b36 b85

theorem d11761 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 33 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b89 : ¬ v 89 := u9x0 (d11757 v h) (neg2 b43) b40 (neg2 b33) b35 b48 b7 b49 (neg2 b34)
  have b70 : ¬ v 70 := u8x0 (d11758 v h) b89 (neg2 b43) (neg2 b33) b84 b48 b49 b36
  have b54 : ¬ v 54 := u8x0 (d11759 v h) b89 (neg2 b43) (neg2 b33) (neg2 b78) b35 b48 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b29 : v 29 := u10x0 (d11760 v h) b70 b89 (neg2 b33) (neg2 b41) b7 b49 (neg2 b34) (neg2 b42) b36
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b75 : ¬ v 75 := u4x0 h.g24.c4248 b47 b48 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  exact u4x4 (d11571 v h) b62 (neg2 b78) b7 b55

theorem d11762 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b43 : ¬ v 43 := u9x0 (d11761 v h) (neg2 b33) (neg2 b41) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b55 : v 55 := u5x2 h.g25.c4311 (neg2 b78) b43 b48 b49
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  have b6 : v 6 := u4x2 (d11674 v h) (neg2 b50) (neg2 b78) b7
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b64 : v 64 := u4x3 h.g19.c3532 b36 (neg2 b55) (neg2 b62)
  have b68 : v 68 := u5x4 h.g21.c3748 (neg2 b75) b40 (neg2 b55) (neg2 b62)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b77 : v 77 := u4x3 (d11590 v h) (neg2 b64) b36 b43
  have b61 : v 61 := u5x3 h.g5.c695 (neg2 b77) b7 (neg2 b50) (neg2 b64)
  have b91 : ¬ v 91 := u5x0 h.g19.c3497 b35 b56 (neg2 b61) (neg2 b68)
  exact u5x5 h.g40.c7396 (neg2 b64) b5 (neg2 b75) b40 b91

theorem d11763 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 33 ∨ v 35 ∨ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b55 : v 55 := u5x2 h.g25.c4311 (neg2 b78) b43 b48 b49
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b64 : v 64 := u4x3 h.g19.c3532 b36 (neg2 b55) (neg2 b62)
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b77 : v 77 := u4x3 (d11590 v h) (neg2 b64) b36 b43
  exact u5x5 h.g5.c695 (neg2 b77) b7 (neg2 b50) b61 (neg2 b64)

theorem d11764 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 61 ∨ ¬ v 75 ∨ ¬ v 41 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  exact u4x4 h.g11.c1947 (neg2 b75) b19 b61 b21

theorem d11765 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 21 ∨ v 56 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21)
  exact u4x4 h.g15.c3015 (neg2 b91) b28 b56 b27

theorem d11766 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 62 ∨ v 40 ∨ v 33 ∨ v 35 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b89 : ¬ v 89 := u4x3 h.g40.c7352 (neg2 b62) b40 b33
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b71 : ¬ v 71 := u5x2 h.g28.c4720 (neg2 b55) b36 (neg2 b78) b89
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b68 : v 68 := u5x4 h.g21.c3748 (neg2 b75) b40 (neg2 b55) (neg2 b62)
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b63 : v 63 := u5x3 h.g19.c3512 (neg2 b91) b35 b33 (neg2 b68)
  have b61 : ¬ v 61 := u4x3 h.g19.c3516 (neg2 b91) b35 b33
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b5 : v 5 := u4x1 h.g5.c651 (neg2 b75) b61 b7
  have b6 : v 6 := u4x0 h.g42.c7575 b71 (neg2 b83) b48
  have b56 : ¬ v 56 := u4x2 h.g26.c4455 (neg2 b83) b48 b49
  have b20 : ¬ v 20 := u7x0 (d11764 v h) (neg2 b6) (neg2 b5) b61 (neg2 b75) (neg2 b41) (neg2 b42)
  have b21 : v 21 := u4x1 h.g12.c2367 (neg2 b91) b56 b20
  have b70 : v 70 := u4x3 h.g12.c2338 (neg2 b90) b20 b56
  have b19 : v 19 := u4x2 h.g11.c2167 (neg2 b83) b20 b69
  have b26 : ¬ v 26 := u7x0 (d11765 v h) (neg2 b19) (neg2 b21) b56 (neg2 b6) (neg2 b5) (neg2 b91)
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  exact u4x4 h.g13.c2649 (neg2 b77) b28 b26 b61

theorem d11767 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 82 ∨ v 55 ∨ v 69 ∨ ¬ v 47 ∨ ¬ v 43 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : v 15 := u5x1 h.g11.c2014 (neg2 b78) b55 b20 b69
  have b19 : v 19 := u4x1 h.g11.c2140 (neg2 b82) b20 b69
  exact u4x4 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b19) (neg2 b47)

theorem d11768 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 40 ∨ v 33 ∨ v 35 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u7x0 (d11763 v h) b33 b35 b48 b7 b49 b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b47 : v 47 := u4x3 h.g40.c7353 (neg2 b62) b40 b33
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b55 : ¬ v 55 := u11x0 (d11766 v h) (neg2 b62) b40 b33 b35 (neg2 b41) b48 b7 b49 (neg2 b42) b36
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b6 : v 6 := u4x2 (d11587 v h) b55 (neg2 b78) b7
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b5 : v 5 := u5x1 h.g41.c7405 (neg2 b64) b33 b40 b91
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b82 : v 82 := u5x3 h.g47.c8274 (neg2 b54) b35 b75 b49
  have b20 : v 20 := u7x0 (d11767 v h) (neg2 b82) b55 b69 (neg2 b47) (neg2 b43) (neg2 b78)
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  exact u4x4 h.g11.c2001 (neg2 b77) b21 b19 b61

theorem d11769 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 54 ∨ v 50 ∨ ¬ v 5 ∨ ¬ v 55 ∨ v 40 ∨ ¬ v 43 ∨ v 33 ∨ v 35 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b85 : ¬ v 85 := u5x4 h.g28.c4712 (neg2 b55) b36 b75 (neg2 b78)
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b71 : ¬ v 71 := u4x1 (d11613 v h) b61 b7 b54
  have b47 : v 47 := u4x1 h.g40.c7380 (neg2 b63) b33 b40
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b6 : v 6 := u4x0 h.g42.c7573 b71 (neg2 b83) b85
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : v 28 := u4x3 h.g12.c2394 b22 b50 b27
  have b21 : v 21 := u4x3 h.g10.c1746 b15 b50 b20
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21) (neg2 b28)

theorem d11770 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 75 ∨ v 56 ∨ v 54 ∨ ¬ v 55 ∨ v 40 ∨ v 33 ∨ v 35 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b90 : ¬ v 90 := u4x0 h.g12.c2338 b20 b56 b70
  have b91 : v 91 := u6x1 (d9471 v h) b33 b40 b90 (neg2 b75) (neg2 b55)
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  have b6 : v 6 := u4x3 h.g8.c1071 (neg2 b91) b7 b56
  have b68 : v 68 := u5x4 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b61
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b89 : ¬ v 89 := u5x4 h.g41.c7496 (neg2 b68) b33 b77 b40
  have b73 : v 73 := u4x1 h.g42.c7629 b20 (neg2 b83) b48
  have b38 : v 38 := u4x1 h.g33.c6019 (neg2 b55) (neg2 b73) b89
  have b3 : v 3 := u5x1 h.g5.c579 (neg2 b73) b54 b61 b7
  exact u4x4 h.g0.c98 (neg2 b3) (neg2 b38) (neg2 b6) (neg2 b41)

theorem d11771 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b33 : ¬ v 33 := u8x0 (d11762 v h) (neg2 b41) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b43 : v 43 := u7x0 (d11763 v h) b33 b35 b48 b7 b49 b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b62 : ¬ v 62 := u10x0 (d11768 v h) b40 b33 b35 (neg2 b41) b48 b7 b49 (neg2 b42) b36
  have b55 : v 55 := u4x3 (d11571 v h) b62 (neg2 b78) b7
  have b5 : v 5 := u4x3 (d11584 v h) (neg2 b78) b62 b7
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b29 : v 29 := u5x1 h.g16.c3162 (neg2 b78) b33 b62 b35
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b75 : v 75 := u12x0 (d11769 v h) b54 b50 (neg2 b5) (neg2 b55) b40 (neg2 b43) b33 b35 b7 b49 b36
  have b20 : v 20 := u12x0 (d11770 v h) (neg2 b75) b56 b54 (neg2 b55) b40 b33 b35 (neg2 b41) b48 b7 b49
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b57 : v 57 := u4x2 h.g10.c1740 b15 b50 b21
  have b19 : v 19 := u5x2 h.g11.c2028 (neg2 b78) b15 b62 b21
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b6 : v 6 := u5x1 h.g8.c1039 (neg2 b90) b56 (neg2 b57) b70
  exact u4x4 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6) (neg2 b20)

theorem d11772 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 21 ∨ ¬ v 75 ∨ ¬ v 40 ∨ v 33 ∨ v 84 ∨ ¬ v 78 ∨ v 35 ∨ ¬ v 41 ∨ v 48 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  have b61 : v 61 := u4x2 h.g11.c1947 (neg2 b75) b19 b21
  have b29 : v 29 := u4x0 h.g15.c3057 b33 (neg2 b61) b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3516 b35 b33 (neg2 b61)
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b66 : ¬ v 66 := u5x0 h.g41.c7453 b19 b33 b84 b91
  have b38 : ¬ v 38 := u4x1 h.g3.c392 (neg2 b31) (neg2 b34) (neg2 b41)
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b62 : v 62 := u5x3 h.g11.c2028 (neg2 b78) b15 b19 b21
  exact u4x4 h.g19.c3586 b38 (neg2 b55) (neg2 b62) b66

theorem d11773 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 75 ∨ ¬ v 40 ∨ v 33 ∨ v 35 ∨ ¬ v 41 ∨ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  have b6 : v 6 := u4x2 (d11674 v h) (neg2 b50) (neg2 b78) b7
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  exact u4x4 h.g5.c651 (neg2 b75) b5 b61 b7

theorem d11774 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 50 ∨ ¬ v 75 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 33 ∨ v 84 ∨ ¬ v 78 ∨ v 35 ∨ ¬ v 41 ∨ v 48 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b20 : ¬ v 20 := u12x0 (d11772 v h) b21 (neg2 b75) (neg2 b40) b33 b84 (neg2 b78) b35 (neg2 b41) b48 b49 (neg2 b34)
  have b19 : v 19 := u4x1 h.g11.c1953 (neg2 b75) b20 b21
  have b15 : v 15 := u4x0 h.g10.c1746 b50 b20 b21
  exact u4x4 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b19) (neg2 b47)

theorem d11775 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 33 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b50 : ¬ v 50 := u8x0 (d11773 v h) (neg2 b75) (neg2 b40) b33 b35 (neg2 b41) b7 b49
  have b21 : v 21 := u13x0 (d11774 v h) b50 (neg2 b75) (neg2 b40) (neg2 b43) b33 b84 (neg2 b78) b35 (neg2 b41) b48 b49 (neg2 b34)
  have b20 : ¬ v 20 := u4x0 h.g2.c294 (neg2 b41) (neg2 b21) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b68 : v 68 := u4x3 h.g11.c1951 (neg2 b75) b19 b20
  have b91 : v 91 := u4x3 h.g41.c7507 (neg2 b68) b33 b84
  have b63 : v 63 := u5x3 h.g19.c3512 (neg2 b91) b35 b33 (neg2 b68)
  have b61 : ¬ v 61 := u4x3 h.g19.c3516 (neg2 b91) b35 b33
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b5 : v 5 := u4x1 h.g5.c651 (neg2 b75) b61 b7
  have b56 : ¬ v 56 := u4x2 h.g26.c4455 (neg2 b83) b48 b49
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  exact u4x4 h.g8.c1071 (neg2 b91) b7 b56 b6

theorem d11776 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 61 ∨ v 75 ∨ v 33 ∨ v 35 ∨ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b71 : ¬ v 71 := u5x0 h.g20.c3637 b36 (neg2 b55) b61 b68
  exact u4x4 h.g42.c7575 b6 b71 (neg2 b83) b48

theorem d11777 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 50 ∨ v 19 ∨ v 20 ∨ v 75 ∨ ¬ v 40 ∨ v 33 ∨ v 35 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b6 : v 6 := u9x0 (d11776 v h) b61 b75 b33 b35 b48 b7 b49 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b77 : ¬ v 77 := u4x0 h.g6.c705 b7 b5 b61
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b83 : ¬ v 83 := u4x0 h.g11.c2167 b20 b19 b69
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  exact u4x4 h.g49.c8535 (neg2 b63) b49 b35 b83

theorem d11778 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 75 ∨ v 33 ∨ v 35 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : ¬ v 89 := u4x0 h.g18.c3462 b33 (neg2 b61) b35
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  exact u4x4 h.g26.c4446 (neg2 b83) b48 b55 b49

theorem d11779 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 75 ∨ ¬ v 40 ∨ v 33 ∨ v 35 ∨ ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : ¬ v 61 := u7x0 (d11778 v h) b75 b33 b35 b48 b49 b36
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b20 : ¬ v 20 := u4x0 h.g2.c294 (neg2 b41) (neg2 b21) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b50 : v 50 := u13x1 (d11777 v h) b61 b19 b20 b75 (neg2 b40) b33 b35 (neg2 b41) b48 b7 b49 b36
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  have b89 : v 89 := u4x2 (d11742 v h) b75 (neg2 b50) (neg2 b78)
  exact u4x4 h.g39.c7160 b19 b33 (neg2 b82) (neg2 b89)

theorem d11780 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 5 ∨ v 75 ∨ v 33 ∨ v 35 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  exact u4x4 h.g38.c7105 b5 b33 (neg2 b82) b85

theorem d11781 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b33 : ¬ v 33 := u8x0 (d11762 v h) (neg2 b41) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b43 : v 43 := u7x0 (d11763 v h) b33 b35 b48 b7 b49 b36
  have b40 : v 40 := u8x0 (d11771 v h) (neg2 b41) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b75 : ¬ v 75 := u10x0 (d11775 v h) (neg2 b40) (neg2 b43) b33 (neg2 b41) b48 b7 b49 (neg2 b34) (neg2 b42)
  have b61 : ¬ v 61 := u7x0 (d11778 v h) b75 b33 b35 b48 b49 b36
  have b6 : v 6 := u9x0 (d11776 v h) b61 b75 b33 b35 b48 b7 b49 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b21 : ¬ v 21 := u11x0 (d11779 v h) b75 (neg2 b40) b33 b35 (neg2 b41) b48 b7 b49 (neg2 b42) b36
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b57 : ¬ v 57 := u4x0 (d11652 v h) (neg2 b78) b5 b7
  have b77 : ¬ v 77 := u4x0 h.g6.c705 b7 b5 b61
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b50 : ¬ v 50 := u8x0 (d11780 v h) b5 b75 b33 b35 b7 b49 b36
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b15 : v 15 := u4x0 h.g10.c1740 b50 b57 b21
  have b47 : v 47 := u5x4 h.g40.c7401 (neg2 b64) b5 b33 b84
  have b91 : v 91 := u5x4 h.g40.c7399 (neg2 b64) b5 b33 b84
  have b19 : ¬ v 19 := u4x2 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b47)
  have b20 : ¬ v 20 := u4x2 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b34)
  exact u5x5 h.g12.c2383 (neg2 b91) b21 b19 b20 b70

theorem d11782 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b43 : v 43 := u7x0 (d11763 v h) b33 b35 b48 b7 b49 b36
  have b57 : ¬ v 57 := u5x0 h.g48.c8373 b7 b35 b83 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b6 : v 6 := u4x2 (d11587 v h) b55 (neg2 b78) b7
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u5x1 h.g40.c7399 (neg2 b64) b33 b84 b91
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b20 : v 20 := u7x0 (d11767 v h) (neg2 b82) b55 b69 (neg2 b47) (neg2 b43) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b66 : ¬ v 66 := u5x0 h.g41.c7453 b19 b33 b84 b91
  have b87 : v 87 := u4x3 h.g39.c7159 b19 b33 (neg2 b82)
  have b59 : ¬ v 59 := u4x2 h.g11.c2137 (neg2 b82) b19 b69
  have b52 : ¬ v 52 := u5x0 h.g28.c4630 b15 b75 (neg2 b78) b89
  have b31 : v 31 := u5x1 h.g18.c3405 (neg2 b87) b33 b63 b35
  have b45 : v 45 := u4x0 h.g23.c4060 b52 b59 b66
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d11783 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 19 ∨ v 21 ∨ ¬ v 20 ∨ v 50 ∨ v 84 ∨ v 83 ∨ v 55 ∨ v 56 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b57 : ¬ v 57 := u4x1 (d11581 v h) (neg2 b78) b55 b7
  have b62 : v 62 := u4x0 (d11571 v h) (neg2 b78) b7 b55
  have b15 : v 15 := u4x0 h.g10.c1740 b50 b57 b21
  have b29 : ¬ v 29 := u4x1 h.g2.c257 (neg2 b15) (neg2 b20) (neg2 b34)
  have b90 : v 90 := u5x4 h.g30.c4915 (neg2 b62) b36 b29 b83
  have b61 : ¬ v 61 := u5x3 h.g16.c3163 (neg2 b78) b29 b33 b69
  have b70 : v 70 := u4x3 h.g22.c3958 (neg2 b90) b41 b56
  have b77 : ¬ v 77 := u4x0 h.g11.c2001 b21 b19 b61
  exact u4x4 h.g45.c8031 (neg2 b70) b48 b77 b84

theorem d11784 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 50 ∨ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b35 : v 35 := u9x0 (d11782 v h) b75 b33 b41 b48 b7 b49 (neg2 b34) b36
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b78 : ¬ v 78 := u15x0 (d11783 v h) b19 b21 (neg2 b20) b50 b84 b83 b55 b56 b33 b41 b48 b7 (neg2 b34) b36
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b57 : ¬ v 57 := u5x3 h.g8.c1066 (neg2 b91) b7 b56 b70
  have b63 : v 63 := u4x3 h.g8.c1065 (neg2 b91) b7 b56
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b15 : v 15 := u4x0 h.g10.c1740 b50 b57 b21
  have b76 : v 76 := u4x2 h.g49.c8517 (neg2 b63) b49 b83
  have b27 : v 27 := u4x0 h.g43.c7668 (neg2 b76) b41 b48
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x2 h.g3.c336 (neg2 b27) (neg2 b34) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g2.c236 (neg2 b15) (neg2 b20) (neg2 b27)
  exact u5x5 h.g12.c2487 (neg2 b71) b22 b26 b61 b28

theorem d11785 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 5 ∨ ¬ v 64 ∨ v 75 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b73 : v 73 := u4x1 h.g42.c7632 b20 b41 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7641 b20 b41 b48
  have b52 : ¬ v 52 := u5x0 h.g43.c7740 b20 b75 b41 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b45 : v 45 := u4x0 h.g23.c4068 b52 b48 b49
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b3 : v 3 := u5x1 h.g34.c6256 (neg2 b64) (neg2 b73) b84 b91
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  exact u4x4 h.g1.c118 (neg2 b3) (neg2 b45) (neg2 b5) (neg2 b47)

theorem d11786 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 64 ∨ v 55 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u4x1 (d11587 v h) b55 b6 b7
  have b77 : v 77 := u5x2 h.g44.c7875 (neg2 b64) b6 b41 b48
  exact u4x4 h.g45.c8067 b7 (neg2 b77) b78 b49

theorem d11787 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 50 ∨ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b6 : v 6 := u7x0 (d11786 v h) (neg2 b64) b55 b41 b48 b7 b49
  have b20 : v 20 := u9x0 (d11785 v h) (neg2 b5) (neg2 b64) b75 b41 b48 b7 b49 b36
  exact u12x12 (d11784 v h) (neg2 b20) (neg2 b6) (neg2 b5) b50 b75 b33 b41 b48 b7 b49 (neg2 b34) b36

theorem d11788 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 75 ∨ v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b35 : v 35 := u9x0 (d11782 v h) b75 b33 b41 b48 b7 b49 (neg2 b34) b36
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b5 : ¬ v 5 := u10x0 (d11787 v h) b50 b75 b33 b41 b48 b7 b49 (neg2 b34) b36
  have b91 : v 91 := u5x4 h.g40.c7399 (neg2 b64) b5 b33 b84
  have b63 : v 63 := u4x3 h.g8.c1065 (neg2 b91) b7 b56
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b77 : ¬ v 77 := u4x2 h.g49.c8526 (neg2 b63) b49 b83
  have b76 : v 76 := u4x2 h.g49.c8517 (neg2 b63) b49 b83
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b85 : ¬ v 85 := u4x1 (d11589 v h) (neg2 b64) b84 b77
  have b27 : v 27 := u4x0 h.g43.c7668 (neg2 b76) b41 b48
  have b29 : v 29 := u8x6 (d10490 v h) (neg2 b35) b85 b70 (neg2 b42) b49 b36 b5
  have b28 : ¬ v 28 := u4x2 h.g3.c336 (neg2 b27) (neg2 b34) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d11789 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b50 : v 50 := u9x0 (d11788 v h) b75 b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b82 : v 82 := u5x3 h.g46.c8166 (neg2 b50) b7 b75 b49
  have b6 : v 6 := u5x1 h.g43.c7686 (neg2 b50) b75 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7133 b33 (neg2 b82) (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7319 b33 b83 (neg2 b89)
  have b47 : v 47 := u4x1 h.g26.c4437 (neg2 b82) b48 b49
  have b5 : v 5 := u4x0 h.g38.c7105 b33 (neg2 b82) b85
  have b71 : ¬ v 71 := u4x0 (d11616 v h) b68 b61 (neg2 b50)
  have b77 : ¬ v 77 := u5x0 h.g5.c694 b7 (neg2 b50) b61 b68
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b8 : ¬ v 8 := u4x0 h.g1.c214 (neg2 b43) (neg2 b12) (neg2 b47)
  exact u5x5 h.g9.c1366 (neg2 b78) b8 b55 b13 b69

theorem d11790 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 61 ∨ ¬ v 6 ∨ v 83 ∨ v 84 ∨ ¬ v 5 ∨ ¬ v 75 ∨ v 33 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b21 : v 21 := u4x3 h.g11.c1947 (neg2 b75) b19 b61
  have b68 : v 68 := u4x3 h.g10.c1945 (neg2 b75) b19 b61
  have b35 : ¬ v 35 := u4x3 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b21)
  have b91 : v 91 := u4x3 h.g41.c7507 (neg2 b68) b33 b84
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  exact u4x4 h.g19.c3513 (neg2 b91) b35 b33 b63

theorem d11791 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 55 ∨ ¬ v 62 ∨ ¬ v 78 ∨ v 83 ∨ v 77 ∨ ¬ v 47 ∨ v 41 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b76 : ¬ v 76 := u4x1 h.g42.c7641 b20 b41 b48
  have b15 : v 15 := u5x1 h.g11.c2014 (neg2 b78) b55 b20 b69
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b19 : ¬ v 19 := u4x2 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b47)
  exact u5x5 h.g12.c2350 (neg2 b90) b20 b19 b63 b70

theorem d11792 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 57 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 83 ∨ v 84 ∨ v 69 ∨ ¬ v 5 ∨ ¬ v 75 ∨ v 33 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b61 : v 61 := u10x1 (d11790 v h) (neg2 b20) (neg2 b6) b83 b84 (neg2 b5) (neg2 b75) b33 b49 (neg2 b34)
  have b29 : v 29 := u5x1 h.g16.c3163 (neg2 b78) b33 (neg2 b61) b69
  have b35 : v 35 := u4x1 h.g48.c8481 (neg2 b61) b83 b49
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  exact u4x4 h.g10.c1758 b15 b19 b57 b21

theorem d11793 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 6 ∨ v 83 ∨ v 84 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 50 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b57 : ¬ v 57 := u4x1 (d11582 v h) (neg2 b50) b7 (neg2 b78)
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b20 : ¬ v 20 := u12x0 (d11792 v h) b57 (neg2 b78) (neg2 b6) b83 b84 b69 (neg2 b5) (neg2 b75) b33 b49 (neg2 b34)
  have b76 : ¬ v 76 := u4x1 h.g42.c7641 b20 b41 b48
  have b55 : v 55 := u11x1 (d11791 v h) b20 (neg2 b62) (neg2 b78) b83 b77 (neg2 b47) b41 b48 b49 b36
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  exact u4x4 h.g22.c3967 (neg2 b90) b41 (neg2 b55) b70

theorem d11794 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 83 ∨ ¬ v 50 ∨ v 33 ∨ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  exact u4x4 h.g40.c7319 (neg2 b61) b33 b83 (neg2 b89)

theorem d11795 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 84 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 50 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b71 : ¬ v 71 := u6x0 (d11794 v h) b83 (neg2 b50) b33 b7 b36
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b78 : ¬ v 78 := u15x0 (d11793 v h) (neg2 b6) b83 b84 b77 (neg2 b5) (neg2 b50) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d11796 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 70 ∨ ¬ v 50 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x2 h.g26.c4455 (neg2 b83) b48 b49
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b76 : ¬ v 76 := u5x2 h.g44.c7827 (neg2 b55) b41 (neg2 b83) b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b78 : ¬ v 78 := u4x2 (d11586 v h) (neg2 b50) b62 b7
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  exact u5x5 h.g18.c3442 (neg2 b89) b33 b56 (neg2 b61) b70

theorem d11797 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 5 ∨ ¬ v 50 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b83 : ¬ v 83 := u9x0 (d11796 v h) b70 (neg2 b50) b33 b41 b48 b7 b49 b36
  have b71 : ¬ v 71 := u6x0 (d11794 v h) b83 (neg2 b50) b33 b7 b36
  have b84 : v 84 := u13x1 (d11795 v h) b83 b77 (neg2 b5) (neg2 b50) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  exact u4x4 h.g45.c8061 b7 b71 (neg2 b84) b49

theorem d11798 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 50 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  have b82 : v 82 := u5x3 h.g47.c8175 (neg2 b50) b7 (neg2 b77) b49
  have b90 : v 90 := u4x3 h.g40.c7321 (neg2 b61) b33 (neg2 b82)
  have b69 : v 69 := u4x3 h.g17.c3271 (neg2 b82) b33 (neg2 b61)
  exact u4x4 h.g22.c3959 (neg2 b90) b41 b56 (neg2 b69)

theorem d11799 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b77 : ¬ v 77 := u7x0 (d11798 v h) (neg2 b50) b33 b41 b48 b7 b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b5 : ¬ v 5 := u11x1 (d11797 v h) b77 (neg2 b50) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b83 : ¬ v 83 := u9x0 (d11796 v h) b70 (neg2 b50) b33 b41 b48 b7 b49 b36
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b71 : ¬ v 71 := u6x0 (d11794 v h) b83 (neg2 b50) b33 b7 b36
  have b89 : ¬ v 89 := u4x3 h.g40.c7319 (neg2 b61) b33 b83
  have b90 : v 90 := u4x3 h.g40.c7318 (neg2 b61) b33 b83
  have b84 : ¬ v 84 := u4x2 h.g45.c8061 b7 b71 b49
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b29 : v 29 := u4x2 (d11715 v h) b89 (neg2 b50) b36
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b43 : v 43 := u4x0 h.g23.c4023 (neg2 b56) b48 b49
  have b20 : v 20 := u11x0 (d11791 v h) b55 (neg2 b62) (neg2 b78) b83 b77 (neg2 b47) b41 b48 b49 b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b66 : v 66 := u4x3 h.g15.c3109 b31 b33 (neg2 b61)
  exact u5x5 h.g30.c5005 (neg2 b66) b15 b77 b84 b91

theorem d11800 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 63 ∨ v 41 ∨ v 48 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4455 b48 (neg2 b56) b49
  exact u4x4 h.g49.c8517 (neg2 b63) b49 b76 b83

theorem d11801 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 5 ∨ ¬ v 64 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b85 : ¬ v 85 := u4x0 (d11588 v h) (neg2 b64) b36 b77
  have b63 : v 63 := u5x3 h.g8.c1081 (neg2 b91) b7 b5 b70
  have b78 : v 78 := u4x2 h.g38.c7093 b5 (neg2 b75) b85
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b56 : ¬ v 56 := u5x0 (d11800 v h) (neg2 b63) b41 b48 b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  exact u5x5 h.g44.c7827 (neg2 b55) b41 (neg2 b76) (neg2 b83) b48

theorem d11802 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 69 ∨ ¬ v 64 ∨ ¬ v 43 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b77 : v 77 := u10x0 (d11801 v h) b5 (neg2 b64) (neg2 b75) b33 b41 b48 b7 b49 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8070 b7 (neg2 b77) b49
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b89 : ¬ v 89 := u5x4 h.g40.c7400 (neg2 b64) b5 b33 b84
  have b91 : v 91 := u5x4 h.g40.c7390 (neg2 b64) b5 (neg2 b75) b84
  have b63 : v 63 := u4x3 h.g8.c1065 (neg2 b91) b7 b56
  have b35 : v 35 := u4x1 h.g19.c3498 (neg2 b91) b56 (neg2 b61)
  have b29 : v 29 := u5x1 h.g16.c3163 (neg2 b78) b33 (neg2 b61) b69
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b76 : ¬ v 76 := u5x2 h.g44.c7827 (neg2 b55) b41 (neg2 b83) b48
  exact u4x4 h.g37.c6876 (neg2 b63) b46 b76 b39

theorem d11803 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 63 ∨ v 76 ∨ ¬ v 43 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  exact u4x4 h.g37.c6876 (neg2 b63) b46 b76 b39

theorem d11804 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 78 ∨ ¬ v 77 ∨ v 57 ∨ ¬ v 91 ∨ ¬ v 63 ∨ v 76 ∨ v 69 ∨ ¬ v 43 ∨ v 50 ∨ v 33 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : v 35 := u4x1 h.g19.c3516 (neg2 b91) b33 (neg2 b61)
  have b29 : v 29 := u5x1 h.g16.c3163 (neg2 b78) b33 (neg2 b61) b69
  have b32 : ¬ v 32 := u7x0 (d11803 v h) (neg2 b29) (neg2 b35) (neg2 b63) b76 (neg2 b43) (neg2 b42)
  have b67 : v 67 := u4x3 h.g16.c3136 b32 b33 (neg2 b61)
  have b81 : ¬ v 81 := u5x0 h.g16.c3244 b32 b33 (neg2 b61) b69
  have b22 : v 22 := u4x0 h.g12.c2387 b50 b57 (neg2 b67)
  exact u6x6 (d9520 v h) (neg2 b35) (neg2 b43) (neg2 b22) (neg2 b77) (neg2 b29) b81

theorem d11805 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 83 ∨ ¬ v 43 ∨ ¬ v 47 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  have b28 : ¬ v 28 := u4x2 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b35)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  exact u4x4 h.g14.c2817 (neg2 b83) b27 b26 b28

theorem d11806 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 35 ∨ v 61 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  exact u4x4 h.g11.c1947 (neg2 b75) b19 b61 b21

theorem d11807 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 29 ∨ v 61 ∨ ¬ v 78 ∨ v 57 ∨ ¬ v 6 ∨ ¬ v 83 ∨ ¬ v 5 ∨ v 69 ∨ v 50 ∨ ¬ v 75 ∨ v 48 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b22 : ¬ v 22 := u7x0 (d11805 v h) (neg2 b35) (neg2 b29) (neg2 b83) (neg2 b43) (neg2 b47) (neg2 b34)
  have b28 : v 28 := u4x3 h.g12.c2388 b22 b50 b57
  have b67 : ¬ v 67 := u4x3 h.g12.c2387 b22 b50 b57
  have b27 : ¬ v 27 := u4x0 h.g3.c336 (neg2 b34) (neg2 b28) (neg2 b35)
  have b53 : ¬ v 53 := u5x2 h.g13.c2671 (neg2 b78) b22 b27 b69
  have b46 : v 46 := u4x0 h.g23.c4095 b53 b48 b49
  have b20 : ¬ v 20 := u7x0 (d11806 v h) (neg2 b35) b61 (neg2 b6) (neg2 b5) (neg2 b75) (neg2 b34)
  have b19 : v 19 := u4x2 h.g11.c2167 (neg2 b83) b20 b69
  have b18 : v 18 := u4x0 h.g10.c1798 b53 b20 b67
  exact u4x4 h.g2.c310 (neg2 b18) (neg2 b46) (neg2 b19) (neg2 b47)

theorem d11808 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 39 ∨ v 60 ∨ v 67 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : ¬ v 12 := u4x0 h.g1.c146 (neg2 b19) (neg2 b14) (neg2 b21)
  have b11 : ¬ v 11 := u4x0 h.g1.c207 (neg2 b39) (neg2 b14) (neg2 b42)
  exact u4x4 h.g9.c1162 b11 b12 b60 b67

theorem d11809 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 90 ∨ ¬ v 29 ∨ v 57 ∨ v 56 ∨ v 50 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u4x0 h.g8.c1092 b50 b57 b14
  have b13 : v 13 := u4x1 h.g10.c1692 (neg2 b90) b56 b14
  exact u4x4 h.g1.c173 (neg2 b8) (neg2 b29) (neg2 b13) (neg2 b34)

theorem d11810 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 14 ∨ ¬ v 62 ∨ ¬ v 82 ∨ v 61 ∨ ¬ v 6 ∨ ¬ v 91 ∨ v 76 ∨ v 56 ∨ ¬ v 5 ∨ v 69 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b21 : v 21 := u4x1 h.g12.c2367 (neg2 b91) b56 b20
  have b40 : ¬ v 40 := u4x1 h.g2.c293 (neg2 b19) (neg2 b21) (neg2 b42)
  have b26 : ¬ v 26 := u7x0 (d11765 v h) (neg2 b19) (neg2 b21) b56 (neg2 b6) (neg2 b5) (neg2 b91)
  have b88 : v 88 := u4x3 h.g39.c7189 b26 b33 b40
  have b67 : ¬ v 67 := u4x3 h.g13.c2594 (neg2 b75) b26 b61
  have b60 : ¬ v 60 := u4x2 h.g14.c2785 (neg2 b82) b26 b69
  have b39 : v 39 := u4x1 h.g37.c6848 (neg2 b62) b76 (neg2 b88)
  exact u7x7 (d11808 v h) (neg2 b14) (neg2 b39) b60 b67 (neg2 b21) (neg2 b19) (neg2 b42)

theorem d11811 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 73 ∨ ¬ v 37 ∨ ¬ v 44 ∨ v 80 ∨ ¬ v 21 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x0 h.g2.c291 (neg2 b39) (neg2 b21) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g4.c428 (neg2 b37) (neg2 b44) (neg2 b39)
  exact u4x4 h.g35.c6492 b18 b73 b80 b46

theorem d11812 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 61 ∨ ¬ v 54 ∨ ¬ v 78 ∨ v 57 ∨ ¬ v 6 ∨ ¬ v 91 ∨ v 84 ∨ ¬ v 83 ∨ v 56 ∨ ¬ v 5 ∨ v 50 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b76 : ¬ v 76 := u5x2 h.g44.c7827 (neg2 b55) b41 (neg2 b83) b48
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b35 : ¬ v 35 := u14x0 (d11807 v h) (neg2 b29) b61 (neg2 b78) b57 (neg2 b6) (neg2 b83) (neg2 b5) b69 b50 (neg2 b75) b48 b49 (neg2 b34)
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b70 : v 70 := u4x3 h.g22.c3958 (neg2 b90) b41 b56
  have b14 : v 14 := u7x0 (d11809 v h) (neg2 b90) (neg2 b29) b57 b56 b50 (neg2 b34)
  have b19 : ¬ v 19 := u14x0 (d11810 v h) (neg2 b14) (neg2 b62) (neg2 b82) b61 (neg2 b6) (neg2 b91) b76 b56 (neg2 b5) b69 (neg2 b75) b33 (neg2 b42)
  have b21 : v 21 := u4x3 h.g11.c1947 (neg2 b75) b19 b61
  have b20 : v 20 := u4x2 h.g11.c2140 (neg2 b82) b19 b69
  have b68 : v 68 := u4x3 h.g10.c1945 (neg2 b75) b19 b61
  have b87 : v 87 := u4x3 h.g39.c7159 b19 b33 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g39.c7160 b19 b33 (neg2 b82)
  have b13 : ¬ v 13 := u4x0 h.g1.c147 (neg2 b20) (neg2 b14) (neg2 b21)
  have b31 : v 31 := u4x1 h.g34.c6374 (neg2 b68) b84 (neg2 b87)
  have b71 : ¬ v 71 := u5x2 h.g28.c4720 (neg2 b55) b36 (neg2 b78) b89
  have b72 : v 72 := u4x1 h.g42.c7605 b13 b41 b48
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b3 : ¬ v 3 := u4x0 h.g0.c77 (neg2 b31) (neg2 b6) (neg2 b34)
  have b80 : ¬ v 80 := u4x2 h.g33.c5791 b3 b71 b85
  have b44 : v 44 := u4x1 h.g32.c5772 (neg2 b70) (neg2 b72) b84
  have b37 : v 37 := u4x1 h.g32.c5371 (neg2 b55) (neg2 b72) b89
  have b73 : ¬ v 73 := u4x2 h.g34.c6420 (neg2 b70) b45 b84
  have b39 : ¬ v 39 := u7x0 (d11811 v h) b73 (neg2 b37) (neg2 b44) b80 (neg2 b21) (neg2 b42)
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  have b32 : v 32 := u4x2 h.g36.c6676 (neg2 b55) b39 b89
  exact u4x4 h.g0.c80 (neg2 b4) (neg2 b32) (neg2 b6) (neg2 b34)

theorem d11813 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 91 ∨ ¬ v 63 ∨ ¬ v 83 ∨ v 56 ∨ v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b6 : v 6 := u4x3 h.g8.c1071 (neg2 b91) b7 b56
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b76 : ¬ v 76 := u5x2 h.g44.c7827 (neg2 b55) b41 (neg2 b83) b48
  have b84 : ¬ v 84 := u4x3 h.g49.c8520 (neg2 b63) b49 b76
  have b75 : v 75 := u8x0 (d11789 v h) b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b50 : ¬ v 50 := u9x0 (d11799 v h) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u12x0 (d11802 v h) b69 (neg2 b64) (neg2 b43) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b61 : ¬ v 61 := u12x0 (d11804 v h) (neg2 b78) (neg2 b77) b57 (neg2 b91) (neg2 b63) b76 b69 (neg2 b43) b50 b33 (neg2 b42)
  have b29 : ¬ v 29 := u20x0 (d11812 v h) b61 (neg2 b54) (neg2 b78) b57 (neg2 b6) (neg2 b91) b84 (neg2 b83) b56 (neg2 b5) b50 (neg2 b75) b33 b41 b48 b49 (neg2 b34) (neg2 b42) b36
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b89 : v 89 := u5x4 h.g28.c4729 (neg2 b55) b36 b29 (neg2 b78)
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b62 : v 62 := u5x3 h.g16.c3160 (neg2 b78) b29 b33 b69
  have b20 : ¬ v 20 := u7x0 (d11806 v h) (neg2 b35) b61 (neg2 b6) (neg2 b5) (neg2 b75) (neg2 b34)
  have b40 : v 40 := u4x1 h.g40.c7352 (neg2 b62) b33 (neg2 b89)
  have b19 : v 19 := u4x1 h.g10.c1945 (neg2 b75) b61 b68
  have b21 : v 21 := u4x1 h.g12.c2367 (neg2 b91) b56 b20
  exact u4x4 h.g2.c293 (neg2 b19) (neg2 b40) (neg2 b21) (neg2 b42)

theorem d11814 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 90 ∨ v 77 ∨ ¬ v 6 ∨ v 84 ∨ v 76 ∨ ¬ v 83 ∨ ¬ v 5 ∨ v 69 ∨ ¬ v 43 ∨ ¬ v 47 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b66 : ¬ v 66 := u5x0 h.g44.c7923 b20 b77 b84 b48
  have b52 : ¬ v 52 := u4x2 h.g11.c2158 (neg2 b83) b20 b69
  have b59 : ¬ v 59 := u5x0 h.g29.c4822 b15 b76 b36 b90
  have b45 : v 45 := u4x0 h.g23.c4068 b52 b48 b49
  have b3 : v 3 := u4x0 h.g4.c469 b52 b59 b66
  exact u4x4 h.g1.c118 (neg2 b3) (neg2 b45) (neg2 b5) (neg2 b47)

theorem d11815 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 20 ∨ v 19 ∨ v 62 ∨ v 69 ∨ v 33 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : v 17 := u5x1 h.g11.c2080 (neg2 b80) b19 b62 b69
  have b31 : v 31 := u5x1 h.g16.c3214 (neg2 b80) b33 b62 b69
  exact u4x4 h.g2.c266 (neg2 b17) (neg2 b31) (neg2 b20) (neg2 b34)

theorem d11816 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 63 ∨ ¬ v 83 ∨ v 56 ∨ v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b76 : ¬ v 76 := u5x2 h.g44.c7827 (neg2 b55) b41 (neg2 b83) b48
  have b84 : ¬ v 84 := u4x3 h.g49.c8520 (neg2 b63) b49 b76
  have b75 : v 75 := u8x0 (d11789 v h) b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b50 : ¬ v 50 := u9x0 (d11799 v h) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u12x0 (d11802 v h) b69 (neg2 b64) (neg2 b43) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b6 : v 6 := u4x3 h.g8.c1071 (neg2 b91) b7 b56
  have b77 : ¬ v 77 := u12x0 (d11813 v h) (neg2 b91) (neg2 b63) (neg2 b83) b56 b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b19 : ¬ v 19 := u14x0 (d11814 v h) b90 b77 (neg2 b6) b84 b76 (neg2 b83) (neg2 b5) b69 (neg2 b43) (neg2 b47) b48 b49 b36
  have b20 : v 20 := u4x1 h.g11.c2167 (neg2 b83) b19 b69
  have b80 : ¬ v 80 := u7x0 (d11815 v h) (neg2 b20) b19 b62 b69 b33 (neg2 b34)
  have b89 : ¬ v 89 := u4x3 h.g39.c7157 b19 b33 b80
  have b29 : v 29 := u4x2 h.g28.c4732 (neg2 b55) b36 b89
  have b71 : ¬ v 71 := u4x2 h.g28.c4723 (neg2 b55) b36 b89
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  exact u5x5 h.g11.c2026 (neg2 b78) b15 b19 b62 b69

theorem d11817 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 54 ∨ v 91 ∨ v 84 ∨ ¬ v 55 ∨ v 69 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 49 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b66 : ¬ v 66 := u5x0 h.g41.c7453 b19 b33 b84 b91
  have b61 : v 61 := u4x2 h.g10.c1945 (neg2 b75) b19 b68
  have b38 : v 38 := u4x0 h.g19.c3589 (neg2 b55) b41 b66
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b31 : v 31 := u4x0 h.g15.c3109 b33 (neg2 b61) b66
  have b35 : v 35 := u4x1 h.g47.c8292 (neg2 b54) b82 b49
  exact u4x4 h.g3.c393 (neg2 b31) (neg2 b38) (neg2 b35) (neg2 b42)

theorem d11818 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 83 ∨ v 56 ∨ v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b76 : ¬ v 76 := u5x2 h.g44.c7827 (neg2 b55) b41 (neg2 b83) b48
  have b75 : v 75 := u8x0 (d11789 v h) b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b50 : ¬ v 50 := u9x0 (d11799 v h) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u12x0 (d11802 v h) b69 (neg2 b64) (neg2 b43) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b84 : ¬ v 84 := u4x3 h.g49.c8520 (neg2 b63) b49 b76
  have b91 : ¬ v 91 := u11x0 (d11816 v h) (neg2 b63) (neg2 b83) b56 b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b71 : ¬ v 71 := u4x0 (d11702 v h) (neg2 b64) b84 b91
  have b40 : v 40 := u4x1 h.g21.c3760 (neg2 b75) b41 b68
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b19 : v 19 := u11x0 (d11817 v h) (neg2 b54) b91 b84 (neg2 b55) b69 (neg2 b75) b33 b41 b49 (neg2 b42)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b21 : ¬ v 21 := u4x2 h.g2.c293 (neg2 b19) (neg2 b40) (neg2 b42)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d11819 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 56 ∨ v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b75 : v 75 := u8x0 (d11789 v h) b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b50 : ¬ v 50 := u9x0 (d11799 v h) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u12x0 (d11802 v h) b69 (neg2 b64) (neg2 b43) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b63 : ¬ v 63 := u10x0 (d11818 v h) (neg2 b83) b56 b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b84 : ¬ v 84 := u4x2 h.g45.c8070 b7 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b19 : v 19 := u11x0 (d11817 v h) (neg2 b54) b91 b84 (neg2 b55) b69 (neg2 b75) b33 b41 b49 (neg2 b42)
  have b40 : v 40 := u4x1 h.g21.c3760 (neg2 b75) b41 b68
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b21 : ¬ v 21 := u4x2 h.g2.c293 (neg2 b19) (neg2 b40) (neg2 b42)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d11820 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 84 ∨ v 15 ∨ ¬ v 19 ∨ v 83 ∨ v 56 ∨ ¬ v 64 ∨ v 50 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : ¬ v 57 := u5x0 h.g48.c8364 b7 (neg2 b77) b83 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8526 b49 (neg2 b77) b83
  have b21 : v 21 := u4x3 h.g10.c1740 b15 b50 b57
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g2.c293 (neg2 b19) (neg2 b21) (neg2 b42)
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  exact u4x4 h.g21.c3760 (neg2 b75) b40 b41 b68

theorem d11821 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 19 ∨ v 83 ∨ v 56 ∨ v 50 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u12x0 (d11802 v h) b69 (neg2 b64) (neg2 b43) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b77 : ¬ v 77 := u14x0 (d11820 v h) b84 b15 (neg2 b19) b83 b56 (neg2 b64) b50 (neg2 b75) b33 b41 b7 b49 (neg2 b42)
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b6 : v 6 := u5x1 h.g44.c7869 (neg2 b64) b77 b84 b48
  have b63 : v 63 := u4x3 h.g8.c1065 (neg2 b91) b7 b56
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b76 : v 76 := u4x2 h.g49.c8517 (neg2 b63) b49 b83
  exact u4x4 h.g42.c7641 b20 (neg2 b76) b41 b48

theorem d11822 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 83 ∨ v 56 ∨ ¬ v 64 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b76 : ¬ v 76 := u4x2 h.g44.c7830 (neg2 b55) b41 b48
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  exact u4x4 h.g8.c1065 (neg2 b91) b7 b56 b63

theorem d11823 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 83 ∨ v 56 ∨ ¬ v 5 ∨ ¬ v 75 ∨ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u9x0 (d11799 v h) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b84 : ¬ v 84 := u9x0 (d11822 v h) b83 b56 (neg2 b64) b41 b48 b7 b49 b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b6 : v 6 := u5x1 h.g44.c7869 (neg2 b64) b77 b84 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b63 : v 63 := u4x3 h.g8.c1065 (neg2 b91) b7 b56
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b76 : v 76 := u4x2 h.g49.c8517 (neg2 b63) b49 b83
  have b20 : ¬ v 20 := u10x0 (d11790 v h) b61 (neg2 b6) b83 b84 (neg2 b5) (neg2 b75) b33 b49 (neg2 b34)
  exact u4x4 h.g42.c7641 b20 (neg2 b76) b41 b48

theorem d11824 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b75 : v 75 := u8x0 (d11789 v h) b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b50 : ¬ v 50 := u9x0 (d11799 v h) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u12x0 (d11802 v h) b69 (neg2 b64) (neg2 b43) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b83 : ¬ v 83 := u9x0 (d11819 v h) b56 b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b84 : ¬ v 84 := u9x0 (d11822 v h) b83 b56 (neg2 b64) b41 b48 b7 b49 b36
  have b19 : ¬ v 19 := u13x1 (d11821 v h) b84 b83 b56 b50 (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b77 : v 77 := u12x0 (d11823 v h) b83 b56 (neg2 b5) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b57 : ¬ v 57 := u5x0 h.g48.c8364 b7 (neg2 b77) b83 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8526 b49 (neg2 b77) b83
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b20 : v 20 := u4x2 h.g11.c1951 (neg2 b75) b19 b68
  exact u12x12 (d11792 v h) (neg2 b20) b57 (neg2 b78) (neg2 b6) b83 b84 b69 (neg2 b5) (neg2 b75) b33 b49 (neg2 b34)

theorem d11825 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 91 ∨ v 63 ∨ ¬ v 5 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  exact u4x4 h.g12.c2379 (neg2 b91) b21 b19 b63

theorem d11826 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b75 : v 75 := u8x0 (d11789 v h) b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b50 : ¬ v 50 := u9x0 (d11799 v h) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b34) b36
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b5 : v 5 := u12x0 (d11802 v h) b69 (neg2 b64) (neg2 b43) (neg2 b75) b33 b41 b48 b7 b49 (neg2 b42) b36
  have b56 : v 56 := u8x0 (d11824 v h) b33 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b84 : ¬ v 84 := u4x0 h.g26.c4482 b49 (neg2 b56) b48
  have b44 : v 44 := u4x0 h.g23.c4050 (neg2 b56) b48 b49
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4293 b49 (neg2 b56) b48
  have b63 : ¬ v 63 := u5x1 (d11800 v h) (neg2 b56) b41 b48 b49
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b6 : v 6 := u5x1 h.g44.c7869 (neg2 b64) b77 b84 b48
  have b85 : ¬ v 85 := u4x0 (d11588 v h) (neg2 b64) b36 b77
  have b87 : ¬ v 87 := u5x4 h.g34.c6248 (neg2 b64) b3 b77 b84
  have b35 : v 35 := u4x1 h.g19.c3513 (neg2 b91) b33 b63
  have b20 : ¬ v 20 := u7x0 (d11825 v h) (neg2 b35) (neg2 b6) (neg2 b91) b63 (neg2 b5) (neg2 b34)
  have b73 : v 73 := u4x1 h.g42.c7632 b20 b41 b48
  have b38 : v 38 := u4x2 h.g33.c5803 b3 (neg2 b73) b85
  have b80 : ¬ v 80 := u4x2 h.g33.c5800 b3 (neg2 b73) b85
  have b40 : ¬ v 40 := u4x2 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b47)
  have b31 : ¬ v 31 := u4x0 h.g3.c393 (neg2 b38) (neg2 b35) (neg2 b42)
  have b37 : ¬ v 37 := u4x0 h.g4.c427 (neg2 b44) (neg2 b38) (neg2 b45)
  have b19 : v 19 := u4x0 h.g39.c7147 (neg2 b75) b80 b87
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b59 : v 59 := u4x2 h.g15.c3107 b31 b33 (neg2 b68)
  have b16 : v 16 := u5x1 h.g32.c5470 (neg2 b59) b76 b37 b90
  exact u4x4 h.g2.c303 (neg2 b16) (neg2 b44) (neg2 b19) (neg2 b47)

theorem d11827 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 91 ∨ v 77 ∨ ¬ v 33 ∨ v 41 ∨ v 48 ∨ v 7 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u4x2 h.g8.c1083 (neg2 b91) b7 b63
  have b50 : ¬ v 50 := u4x2 h.g8.c1074 (neg2 b91) b7 b63
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  exact u5x5 h.g44.c7875 (neg2 b64) b6 b77 b41 b48

theorem d11828 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 5 ∨ v 57 ∨ v 85 ∨ v 70 ∨ v 77 ∨ v 84 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : v 43 := u4x2 (d11590 v h) (neg2 b64) b36 b77
  have b47 : v 47 := u5x4 h.g40.c7383 (neg2 b64) b5 b77 b84
  have b89 : ¬ v 89 := u5x4 h.g40.c7382 (neg2 b64) b5 b77 b84
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b50 : ¬ v 50 := u4x1 (d11715 v h) b89 b29 b36
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  exact u8x8 (d10490 v h) (neg2 b35) b85 b70 (neg2 b42) b49 b36 b29 b5

theorem d11829 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 77 ∨ v 84 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b33 : v 33 := u7x0 (d11826 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b63 : v 63 := u9x0 (d11827 v h) (neg2 b91) b77 (neg2 b33) b41 b48 b7 (neg2 b34) b36
  have b56 : ¬ v 56 := u5x0 (d11800 v h) (neg2 b63) b41 b48 b49
  have b85 : ¬ v 85 := u5x0 h.g21.c3823 b36 b56 b41 b70
  have b6 : v 6 := u4x3 h.g8.c1071 (neg2 b91) b7 b56
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b64 : ¬ v 64 := u11x0 (d11828 v h) b5 b57 b85 b70 b77 b84 (neg2 b33) b49 (neg2 b42) b36
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  exact u4x4 h.g49.c8535 (neg2 b63) b49 b35 b83

theorem d11830 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u7x0 (d11826 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b6 : v 6 := u4x2 (d11674 v h) (neg2 b50) (neg2 b78) b7
  have b71 : ¬ v 71 := u4x0 (d11615 v h) b61 (neg2 b50) b7
  have b85 : ¬ v 85 := u4x3 (d11551 v h) (neg2 b50) b63 b7
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  exact u4x4 h.g38.c7087 b5 b71 (neg2 b82) b85

theorem d11831 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 84 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u7x0 (d11830 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b91 : ¬ v 91 := u9x0 (d11829 v h) b77 b84 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  exact u4x4 (d11595 v h) b91 (neg2 b64) b77 b36

theorem d11832 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 47 ∨ v 84 ∨ ¬ v 64 ∨ ¬ v 33 ∨ v 41 ∨ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b29 : v 29 := u4x2 (d11710 v h) b91 (neg2 b64) b84
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  exact u5x5 h.g40.c7390 (neg2 b64) b5 (neg2 b75) b84 b91

theorem d11833 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u7x0 (d11830 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u7x0 (d11826 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b77 : v 77 := u8x0 (d11831 v h) b84 b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b91 : v 91 := u10x0 (d11832 v h) (neg2 b47) b84 (neg2 b64) (neg2 b33) b41 b48 b49 (neg2 b34) b36
  have b6 : v 6 := u4x3 h.g8.c1071 (neg2 b91) b7 b56
  have b63 : v 63 := u4x3 h.g8.c1065 (neg2 b91) b7 b56
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b61 : v 61 := u5x3 h.g6.c704 (neg2 b77) b7 b5 (neg2 b64)
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b35 : v 35 := u4x1 h.g19.c3498 (neg2 b91) b56 (neg2 b61)
  have b75 : v 75 := u5x2 h.g44.c7818 (neg2 b55) b41 (neg2 b83) b48
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  exact u4x4 h.g38.c7099 b5 (neg2 b75) b40 b85

theorem d11834 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 7 ∨ v 36 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u7x0 (d11781 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u7x0 (d11826 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b84 : v 84 := u7x0 (d11833 v h) b48 b7 b49 (neg2 b34) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b35 : v 35 := u4x1 h.g46.c8079 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b76 : ¬ v 76 := u4x2 h.g44.c7830 (neg2 b55) b41 b48
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  exact u4x4 h.g22.c3943 (neg2 b89) b40 b63 b70

theorem d11835 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u6x0 (d11834 v h) b7 b36 b49 (neg2 b34) (neg2 b42)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b89 : v 89 := u6x0 (d10777 v h) b7 b6 b29 b36 b85
  have b41 : v 41 := u11x6 (d11431 v h) b6 b85 b36 (neg2 b47) b33 b29 b7 b49 (neg2 b34) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b78 : ¬ v 78 := u5x0 h.g16.c3160 b29 b33 b62 b69
  exact u4x4 h.g46.c8076 b7 b35 b78 b49

theorem d11836 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 33 ∨ v 35 ∨ ¬ v 77 ∨ v 40 ∨ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  exact u4x4 h.g47.c8292 (neg2 b54) b35 b82 b49

theorem d11837 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 33 ∨ v 35 ∨ ¬ v 41 ∨ ¬ v 78 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b5 : v 5 := u4x3 (d11584 v h) (neg2 b78) b62 b7
  have b29 : v 29 := u5x1 h.g16.c3162 (neg2 b78) b33 b62 b35
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u9x9 (d10251 v h) b43 b50 b6 b36 b33 (neg2 b48) (neg2 b41) b7 (neg2 b70)

theorem d11838 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 62 ∨ v 89 ∨ v 33 ∨ v 84 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b50 : ¬ v 50 := u4x2 h.g6.c702 (neg2 b77) b7 b6
  have b43 : v 43 := u8x3 (d10249 v h) (neg2 b62) b40 b84 b50 b6 b36 b33
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  exact u4x4 h.g28.c4705 (neg2 b54) b29 b36 b89

theorem d11839 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ ¬ v 41 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8070 b7 (neg2 b77) b49
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b89 : ¬ v 89 := u7x0 (d11836 v h) b33 b35 (neg2 b77) b40 b7 b49
  have b62 : v 62 := u9x0 (d11837 v h) b33 b35 (neg2 b41) (neg2 b78) (neg2 b48) b7 (neg2 b34) b36
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b6 : v 6 := u10x0 (d11838 v h) (neg2 b62) b89 b33 b84 (neg2 b77) (neg2 b48) b7 (neg2 b34) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b91 : v 91 := u5x4 h.g40.c7399 (neg2 b64) b5 b33 b84
  have b61 : v 61 := u5x3 h.g6.c704 (neg2 b77) b7 b5 (neg2 b64)
  exact u4x4 h.g19.c3516 (neg2 b91) b35 b33 (neg2 b61)

theorem d11840 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 64 ∨ v 63 ∨ v 47 ∨ v 40 ∨ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  exact u4x4 (d11700 v h) (neg2 b64) (neg2 b71) b36 b91

theorem d11841 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 61 ∨ v 63 ∨ v 47 ∨ ¬ v 33 ∨ v 35 ∨ v 84 ∨ ¬ v 77 ∨ v 40 ∨ v 7 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b5 : v 5 := u7x0 (d11840 v h) (neg2 b64) b63 b47 b40 b7 b36
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b91 : v 91 := u5x4 h.g44.c7876 (neg2 b64) b6 (neg2 b76) b84
  exact u4x4 h.g19.c3507 (neg2 b91) b35 (neg2 b54) (neg2 b61)

theorem d11842 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : v 77 := u6x0 (d11835 v h) b7 b49 (neg2 b34) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8070 b7 (neg2 b77) b49
  have b48 : v 48 := u6x0 (d11834 v h) b7 b36 b49 (neg2 b34) (neg2 b42)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b33 : v 33 := u9x0 (d11839 v h) b35 (neg2 b41) (neg2 b77) (neg2 b48) b7 b49 (neg2 b34) b36
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b62 : ¬ v 62 := u12x0 (d11841 v h) (neg2 b61) b63 b47 (neg2 b33) b35 b84 (neg2 b77) b40 b7 (neg2 b34) b36
  have b43 : v 43 := u5x1 h.g25.c4323 (neg2 b78) b47 b62 b49
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  exact u4x4 h.g15.c3039 b29 b50 (neg2 b61) b35

theorem d11843 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 69 ∨ ¬ v 64 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8070 b7 (neg2 b77) b49
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b5 : v 5 := u7x0 (d11840 v h) (neg2 b64) b63 b47 b40 b7 b36
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b29 : v 29 := u5x1 h.g16.c3154 (neg2 b78) (neg2 b54) (neg2 b61) b69
  have b43 : v 43 := u4x3 h.g28.c4716 (neg2 b55) b36 b75
  exact u4x4 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34) (neg2 b48)

theorem d11844 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 63 ∨ v 33 ∨ v 69 ∨ ¬ v 64 ∨ ¬ v 77 ∨ v 40 ∨ ¬ v 48 ∨ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b84 : ¬ v 84 := u4x2 h.g45.c8070 b7 (neg2 b77) b49
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b56 : ¬ v 56 := u5x0 h.g47.c8335 b49 (neg2 b77) b82 b89
  have b6 : v 6 := u4x1 h.g8.c1044 (neg2 b90) b56 b7
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  exact u5x5 h.g40.c7399 (neg2 b64) b5 b33 b84 b91

theorem d11845 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 33 ∨ v 41 ∨ ¬ v 77 ∨ v 40 ∨ ¬ v 48 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b61 : ¬ v 61 := u10x0 (d11844 v h) b63 b33 b69 (neg2 b64) (neg2 b77) b40 (neg2 b48) b7 b49
  have b85 : ¬ v 85 := u7x4 (d11383 v h) b61 (neg2 b77) b49 (neg2 b47) b7 (neg2 b48)
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b56 : ¬ v 56 := u5x2 h.g25.c4286 (neg2 b77) b49 b61 (neg2 b70)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  exact u4x4 (d11700 v h) (neg2 b64) (neg2 b71) b36 b91

theorem d11846 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 41 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b33 : ¬ v 33 := u9x0 (d11843 v h) b69 (neg2 b64) (neg2 b77) (neg2 b48) b7 b49 (neg2 b34) b36
  have b63 : v 63 := u9x0 (d11845 v h) b33 b41 (neg2 b77) b40 (neg2 b48) b7 b49 b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b85 : ¬ v 85 := u7x4 (d11383 v h) b61 (neg2 b77) b49 (neg2 b47) b7 (neg2 b48)
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b43 : v 43 := u4x0 h.g23.c4011 b50 (neg2 b63) b49
  have b29 : v 29 := u11x5 (d11431 v h) b6 b85 b36 (neg2 b47) b33 b41 b7 b49 (neg2 b34) (neg2 b48)
  exact u4x4 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34) (neg2 b48)

theorem d11847 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 49 ∨ v 36 ∨ ¬ v 42 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u6x0 (d11834 v h) b7 b36 b49 (neg2 b34) (neg2 b42)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b77 : v 77 := u6x0 (d11835 v h) b7 b49 (neg2 b34) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b41 : ¬ v 41 := u6x0 (d11842 v h) b7 b49 (neg2 b34) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b33 : ¬ v 33 := u9x0 (d11843 v h) b69 (neg2 b64) (neg2 b77) (neg2 b48) b7 b49 (neg2 b34) b36
  have b63 : v 63 := u9x0 (d11845 v h) b33 b41 (neg2 b77) b40 (neg2 b48) b7 b49 b36
  have b61 : v 61 := u8x0 (d11846 v h) b41 (neg2 b77) (neg2 b48) b7 b49 (neg2 b34) b36
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b29 : v 29 := u5x1 h.g16.c3163 (neg2 b78) b33 (neg2 b61) b69
  have b50 : ¬ v 50 := u5x0 h.g47.c8175 b7 (neg2 b77) b82 b49
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u4x4 h.g23.c4011 b43 b50 (neg2 b63) b49

theorem d11848 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 69 ∨ ¬ v 64 ∨ v 56 ∨ ¬ v 54 ∨ v 33 ∨ ¬ v 77 ∨ v 40 ∨ ¬ v 7 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b6 : v 6 := u4x1 h.g8.c1043 (neg2 b90) b56 (neg2 b64)
  have b35 : v 35 := u5x1 h.g47.c8281 (neg2 b54) (neg2 b77) b82 b89
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d11849 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 41 ∨ v 84 ∨ v 56 ∨ ¬ v 83 ∨ ¬ v 63 ∨ v 33 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b50 : ¬ v 50 := u4x2 h.g7.c863 (neg2 b83) b6 (neg2 b64)
  have b55 : v 55 := u4x2 h.g7.c854 (neg2 b83) b6 (neg2 b64)
  have b90 : ¬ v 90 := u4x0 h.g8.c1043 b6 b56 (neg2 b64)
  have b85 : ¬ v 85 := u4x2 (d11560 v h) (neg2 b64) b56 b6
  have b43 : v 43 := u4x0 h.g23.c4011 b50 (neg2 b63) b49
  have b76 : ¬ v 76 := u5x3 (d9469 v h) b41 b84 b33 (neg2 b55)
  have b57 : ¬ v 57 := u4x1 (d11643 v h) b76 b36 b90
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  exact u5x5 h.g20.c3643 (neg2 b71) b36 (neg2 b55) b41 b68

theorem d11850 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 63 ∨ v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : ¬ v 84 := u4x3 h.g49.c8529 (neg2 b63) b49 (neg2 b77)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b56 : ¬ v 56 := u5x2 h.g25.c4289 (neg2 b77) b49 (neg2 b63) (neg2 b70)
  have b54 : v 54 := u5x2 h.g25.c4280 (neg2 b77) b49 (neg2 b63) (neg2 b70)
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b61 : ¬ v 61 := u10x0 (d11848 v h) b69 (neg2 b64) b56 (neg2 b54) b33 (neg2 b77) b40 (neg2 b7) (neg2 b34)
  have b6 : v 6 := u11x0 (d11849 v h) b41 b84 b56 (neg2 b83) (neg2 b63) b33 (neg2 b48) b49 (neg2 b34) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b75 : ¬ v 75 := u4x0 h.g5.c650 b5 b61 (neg2 b64)
  have b29 : v 29 := u8x5 (d9746 v h) b61 b49 b35 b36 (neg2 b77) (neg2 b70) b5
  have b57 : ¬ v 57 := u4x1 (d11739 v h) (neg2 b64) (neg2 b85) b5
  have b50 : ¬ v 50 := u4x1 (d11719 v h) b75 (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d11851 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b54 : v 54 := u5x2 h.g25.c4280 (neg2 b77) b49 (neg2 b63) (neg2 b70)
  have b56 : ¬ v 56 := u5x2 h.g25.c4289 (neg2 b77) b49 (neg2 b63) (neg2 b70)
  have b41 : v 41 := u9x0 (d11850 v h) (neg2 b63) b33 (neg2 b77) (neg2 b48) (neg2 b7) b49 (neg2 b34) b36
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b90 : v 90 := u5x4 h.g40.c7348 (neg2 b62) b40 b33 (neg2 b82)
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  exact u4x4 h.g8.c1043 (neg2 b90) b6 b56 (neg2 b64)

theorem d11852 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 84 ∨ v 91 ∨ v 6 ∨ v 63 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u4x2 (d11710 v h) b91 (neg2 b64) b84
  have b76 : ¬ v 76 := u5x2 h.g44.c7876 (neg2 b64) b6 b84 b91
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b57 : ¬ v 57 := u4x0 (d11640 v h) b76 b43 b36
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b85 : v 85 := u7x3 (d10971 v h) b57 b40 b6 b36 b43 b49
  exact u4x4 (d11561 v h) (neg2 b64) b63 (neg2 b85) b56

theorem d11853 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u8x0 (d11851 v h) b33 (neg2 b77) (neg2 b48) b49 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b64 : ¬ v 64 := u9x0 (d11852 v h) b84 b91 b6 b63 (neg2 b48) b49 (neg2 b34) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b71 : ¬ v 71 := u4x0 (d11659 v h) b54 b68 b6
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  exact u4x4 h.g42.c7574 b6 b71 (neg2 b83) (neg2 b90)

theorem d11855 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 6 ∨ v 41 ∨ v 63 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b84 : v 84 := u9x1 (d11852 v h) (neg2 b64) b91 b6 b63 (neg2 b48) b49 (neg2 b34) b36
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b56 : ¬ v 56 := u4x0 h.g47.c8340 b49 (neg2 b77) (neg2 b84)
  exact u4x4 (d11561 v h) (neg2 b64) b63 (neg2 b85) b56

theorem d11856 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 6 ∨ ¬ v 64 ∨ v 41 ∨ v 63 ∨ v 33 ∨ ¬ v 77 ∨ v 40 ∨ ¬ v 70 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b56 : v 56 := u4x3 (d11561 v h) (neg2 b64) b63 (neg2 b85)
  exact u5x5 h.g25.c4286 (neg2 b77) b49 (neg2 b56) b61 (neg2 b70)

theorem d11857 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 41 ∨ v 63 ∨ v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : v 71 := u10x0 (d11856 v h) b6 (neg2 b64) b41 b63 b33 (neg2 b77) b40 (neg2 b70) b49
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  exact u4x4 h.g28.c4705 (neg2 b54) b29 b36 b89

theorem d11858 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b63 : ¬ v 63 := u8x0 (d11851 v h) b33 (neg2 b77) (neg2 b48) b49 (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u8x0 (d11853 v h) b33 (neg2 b77) (neg2 b48) b49 (neg2 b34) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b6 : v 6 := u9x0 (d11857 v h) b41 b63 b33 (neg2 b77) (neg2 b48) b49 (neg2 b34) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  exact u4x4 (d11553 v h) (neg2 b64) b63 b5 (neg2 b85)

theorem d11859 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 41 ∨ ¬ v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b89 : ¬ v 89 := u4x0 h.g8.c1028 b5 b63 (neg2 b64)
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b43 : v 43 := u4x1 h.g31.c5124 (neg2 b70) (neg2 b71) b84
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b29 : v 29 := u7x5 (d10475 v h) b50 (neg2 b71) b41 b35 b36 b5
  exact u4x4 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34) (neg2 b48)

theorem d11860 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 6 ∨ ¬ v 64 ∨ v 47 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u4x0 (d11735 v h) (neg2 b64) b5 b6
  exact u4x4 h.g38.c7092 b5 b71 b40 b47

theorem d11861 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 33 ∨ ¬ v 77 ∨ ¬ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b6 : ¬ v 6 := u9x0 (d11859 v h) b41 (neg2 b33) (neg2 b77) (neg2 b48) (neg2 b7) b49 (neg2 b34) b36
  have b91 : v 91 := u9x0 (d11855 v h) b6 b41 b63 (neg2 b77) (neg2 b48) b49 (neg2 b34) b36
  have b5 : v 5 := u5x0 (d11860 v h) b6 (neg2 b64) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b29 : v 29 := u8x2 (d10348 v h) b40 b35 b36 b47 b49 b6 (neg2 b70)
  have b56 : v 56 := u4x2 h.g18.c3495 (neg2 b91) b35 b63
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u4x4 h.g28.c4743 (neg2 b56) b43 b75 b36

theorem d11862 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b33 : v 33 := u7x0 (d11858 v h) (neg2 b77) (neg2 b48) b49 (neg2 b34) (neg2 b42) b36
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b41 : v 41 := u8x0 (d11861 v h) (neg2 b33) (neg2 b77) (neg2 b48) (neg2 b7) b49 (neg2 b34) b36
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b29 : v 29 := u8x2 (d10348 v h) b40 b35 b36 b47 b49 b6 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b56 : ¬ v 56 := u4x0 h.g28.c4743 b43 b75 b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b85 : v 85 := u4x3 h.g42.c7573 b6 b71 (neg2 b83)
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  exact u5x5 h.g21.c3818 (neg2 b85) b36 b56 b63 (neg2 b69)

theorem d11863 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 35 ∨ v 6 ∨ v 33 ∨ v 29 ∨ v 77 ∨ v 40 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b68 : ¬ v 68 := u5x0 h.g41.c7495 b33 b77 b40 b91
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b71 : ¬ v 71 := u5x0 h.g20.c3646 b36 b40 b61 b68
  have b78 : ¬ v 78 := u4x1 (d11575 v h) b69 b6 b55
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d11864 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u6x0 (d11862 v h) (neg2 b48) b49 (neg2 b34) (neg2 b42) b36
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b63 : v 63 := u8x0 (d11863 v h) b35 b6 b33 b29 b77 b40 b36
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b69 : ¬ v 69 := u5x4 h.g20.c3647 (neg2 b71) b36 b40 b61
  have b68 : v 68 := u5x4 h.g20.c3646 (neg2 b71) b36 b40 b61
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  exact u4x4 h.g33.c6028 (neg2 b55) b38 b31 b89

theorem d11865 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u6x0 (d11862 v h) (neg2 b48) b49 (neg2 b34) (neg2 b42) b36
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b41 : ¬ v 41 := u6x0 (d11864 v h) (neg2 b48) b49 (neg2 b34) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b89 : v 89 := u5x4 h.g28.c4696 (neg2 b54) b29 (neg2 b71) b36
  exact u4x4 h.g41.c7514 (neg2 b68) b33 b40 (neg2 b89)

theorem d11866 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 41 ∨ v 77 ∨ v 48 ∨ ¬ v 7 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b64 : ¬ v 64 := u5x0 h.g44.c7875 b6 b77 b41 b48
  have b5 : v 5 := u5x3 (d10605 v h) b6 (neg2 b71) b36 b70
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  exact u4x4 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7) (neg2 b42)

theorem d11867 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 5 ∨ v 35 ∨ v 69 ∨ v 70 ∨ v 41 ∨ v 33 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b62 : v 62 := u4x0 (d11576 v h) (neg2 b78) b69 b5
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  exact u4x4 h.g29.c4903 (neg2 b62) b36 b76 b90

theorem d11868 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 36 ∨ v 69 ∨ v 70 ∨ v 41 ∨ v 33 ∨ v 48 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u10x0 (d11867 v h) b5 b35 b69 b70 b41 b33 b48 b49 b36
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  exact u5x5 (d11800 v h) (neg2 b56) (neg2 b63) b41 b48 b49

theorem d11869 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 33 ∨ v 77 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b6 : v 6 := u7x0 (d11866 v h) b41 b77 b48 (neg2 b7) (neg2 b42) b36
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b5 : v 5 := u9x0 (d11868 v h) b35 b36 b69 b70 b41 b33 b48 b49
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b43 : v 43 := u4x2 (d11590 v h) (neg2 b64) b36 b77
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b63 : v 63 := u5x3 h.g19.c3511 (neg2 b91) b35 b33 b70
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b47 : v 47 := u4x1 h.g40.c7380 (neg2 b63) b33 b40
  have b55 : v 55 := u5x2 h.g26.c4441 (neg2 b83) b48 (neg2 b63) b69
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b19 : ¬ v 19 := u14x0 (d11814 v h) b90 b77 (neg2 b6) b84 b76 (neg2 b83) (neg2 b5) b69 (neg2 b43) (neg2 b47) b48 b49 b36
  have b20 : v 20 := u4x1 h.g11.c2167 (neg2 b83) b19 b69
  have b21 : v 21 := u4x3 h.g11.c1947 (neg2 b75) b19 b61
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d11870 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 69 ∨ v 40 ∨ v 70 ∨ v 6 ∨ v 35 ∨ v 77 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b56 : ¬ v 56 := u5x2 h.g26.c4450 (neg2 b83) b48 (neg2 b63) b69
  have b64 : ¬ v 64 := u5x0 h.g44.c7872 b6 b77 (neg2 b83) b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7584 b6 (neg2 b83) b48
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  exact u4x4 (d11643 v h) b76 (neg2 b57) b36 b90

theorem d11871 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 40 ∨ v 70 ∨ v 6 ∨ v 35 ∨ v 33 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  exact u4x4 (d11643 v h) b76 (neg2 b57) b36 b90

theorem d11872 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 70 ∨ v 6 ∨ v 35 ∨ v 33 ∨ v 77 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b63 : v 63 := u5x3 h.g19.c3511 (neg2 b91) b35 b33 b70
  exact u4x4 h.g49.c8538 (neg2 b63) b49 b35 (neg2 b84)

theorem d11873 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 6 ∨ v 35 ∨ v 33 ∨ v 77 ∨ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u9x0 (d11872 v h) b70 b6 b35 b33 b77 b48 b49 b36
  have b40 : v 40 := u9x1 (d11871 v h) b64 b70 b6 b35 b33 b48 b49 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b85 : ¬ v 85 := u4x2 (d11663 v h) b6 b5 b70
  have b71 : ¬ v 71 := u5x1 (d10605 v h) b6 b36 b5 b70
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b91 : v 91 := u9x1 (d10616 v h) b6 b35 b54 b71 b49 b85 b36 b5
  exact u5x5 h.g19.c3511 (neg2 b91) b35 b33 b63 b70

theorem d11874 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 35 ∨ v 36 ∨ v 33 ∨ v 77 ∨ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u10x0 (d11873 v h) b6 b35 b33 b77 b48 (neg2 b7) b49 (neg2 b42) b36
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b64 : v 64 := u4x3 h.g19.c3532 b36 (neg2 b55) (neg2 b62)
  exact u4x4 (d11595 v h) b91 (neg2 b64) b77 b36

theorem d11875 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 77 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b41 : v 41 := u7x0 (d11869 v h) b33 b77 b49 (neg2 b34) (neg2 b42) b36
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  exact u9x9 (d11874 v h) b6 b35 b36 b33 b77 b48 (neg2 b7) b49 (neg2 b42)

theorem d11876 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 40 ∨ v 35 ∨ v 6 ∨ ¬ v 33 ∨ v 77 ∨ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u7x1 (d11866 v h) b6 b77 b48 (neg2 b7) (neg2 b42) b36
  have b47 : v 47 := u4x0 (d10375 v h) b49 b48 (neg2 b70)
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b21 : v 21 := u4x0 h.g46.c8133 b35 (neg2 b84) b49
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b69 : ¬ v 69 := u5x4 h.g22.c3935 (neg2 b89) b40 (neg2 b55) b63
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b20 : ¬ v 20 := u4x0 h.g2.c294 (neg2 b41) (neg2 b21) (neg2 b42)
  have b62 : ¬ v 62 := u4x0 h.g40.c7334 b40 b76 (neg2 b89)
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b71 : ¬ v 71 := u5x0 h.g20.c3637 b36 (neg2 b55) b61 b68
  have b5 : v 5 := u5x1 h.g39.c7199 (neg2 b57) b76 b40 (neg2 b89)
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b22 : v 22 := u5x1 h.g13.c2674 (neg2 b78) b26 b62 b69
  have b15 : v 15 := u5x1 h.g11.c2032 (neg2 b78) b19 b20 b69
  exact u4x4 h.g2.c237 (neg2 b15) (neg2 b22) (neg2 b21) (neg2 b28)

theorem d11877 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 57 ∨ v 70 ∨ v 35 ∨ v 6 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  exact u4x4 (d11643 v h) b76 (neg2 b57) b36 b90

theorem d11878 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 89 ∨ v 69 ∨ ¬ v 57 ∨ v 62 ∨ v 64 ∨ v 70 ∨ v 35 ∨ v 6 ∨ ¬ v 33 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b56 : v 56 := u4x2 h.g8.c1042 (neg2 b90) b6 b70
  have b50 : ¬ v 50 := u5x2 h.g8.c1048 (neg2 b90) b6 (neg2 b57) b70
  have b82 : v 82 := u5x3 h.g47.c8344 (neg2 b56) b49 b35 b89
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d11879 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 64 ∨ v 70 ∨ v 40 ∨ v 35 ∨ v 6 ∨ ¬ v 33 ∨ v 77 ∨ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b63 : ¬ v 63 := u10x0 (d11870 v h) b69 b40 b70 b6 b35 b77 b48 b49 b36
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b90 : ¬ v 90 := u12x0 (d11878 v h) b89 b69 (neg2 b57) b62 b64 b70 b35 b6 (neg2 b33) b49 (neg2 b34)
  have b71 : ¬ v 71 := u4x1 (d11629 v h) (neg2 b57) b90 b36
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b47 : v 47 := u4x2 h.g25.c4275 (neg2 b76) b48 b49
  have b50 : ¬ v 50 := u4x3 (d11666 v h) b69 (neg2 b78) b6
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b29 : v 29 := u4x2 (d11625 v h) (neg2 b57) b90 b36
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d11880 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 70 ∨ v 40 ∨ v 35 ∨ v 6 ∨ ¬ v 33 ∨ v 77 ∨ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b84 : ¬ v 84 := u8x0 (d11877 v h) (neg2 b57) b70 b35 b6 b48 b49 b36
  have b69 : v 69 := u12x0 (d11879 v h) b64 b70 b40 b35 b6 (neg2 b33) b77 b48 b49 (neg2 b34) b36
  have b47 : v 47 := u4x3 h.g41.c7524 (neg2 b69) b40 b77
  have b89 : ¬ v 89 := u5x4 h.g41.c7517 (neg2 b69) b40 b77 b84
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b50 : ¬ v 50 := u4x1 (d11715 v h) b89 b29 b36
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b71 : ¬ v 71 := u5x0 h.g20.c3629 b36 b54 b61 (neg2 b69)
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d11881 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 40 ∨ v 36 ∨ v 35 ∨ v 6 ∨ ¬ v 33 ∨ v 77 ∨ v 48 ∨ v 49 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : v 64 := u11x0 (d11880 v h) b70 b40 b35 b6 (neg2 b33) b77 b48 b49 (neg2 b34) b36
  have b43 : v 43 := u4x2 (d11590 v h) (neg2 b64) b36 b77
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b47 : v 47 := u4x2 h.g26.c4491 (neg2 b84) b49 b48
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b89 : ¬ v 89 := u5x0 h.g22.c3934 b40 (neg2 b55) b63 b70
  exact u4x4 h.g28.c4732 (neg2 b55) b36 b29 b89

theorem d11882 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 77 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u6x0 (d11875 v h) b77 b49 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b41 : v 41 := u7x1 (d11866 v h) b6 b77 b48 (neg2 b7) (neg2 b42) b36
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b70 : ¬ v 70 := u11x0 (d11876 v h) b40 b35 b6 (neg2 b33) b77 b48 (neg2 b7) b49 (neg2 b42) b36
  exact u10x10 (d11881 v h) b70 b40 b36 b35 b6 (neg2 b33) b77 b48 b49 (neg2 b34)

theorem d11884 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 89 ∨ v 85 ∨ ¬ v 64 ∨ v 5 ∨ v 35 ∨ v 41 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x1 (d11715 v h) b89 b29 b36
  have b71 : ¬ v 71 := u7x1 (d10475 v h) b50 b41 b35 b36 b29 b5
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  exact u4x4 (d11740 v h) (neg2 b64) (neg2 b57) (neg2 b78) b5

theorem d11885 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 64 ∨ v 5 ∨ v 77 ∨ v 48 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : ¬ v 84 := u4x0 h.g26.c4491 b49 b47 b48
  exact u5x5 h.g40.c7383 (neg2 b64) b5 b77 b84 b47

theorem d11886 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 5 ∨ v 35 ∨ v 41 ∨ ¬ v 33 ∨ v 77 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b85 : ¬ v 85 := u4x0 (d11588 v h) (neg2 b64) b36 b77
  have b43 : v 43 := u4x2 (d11590 v h) (neg2 b64) b36 b77
  have b47 : v 47 := u6x0 (d11885 v h) (neg2 b64) b5 b77 b48 b49
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b89 : v 89 := u8x1 (d11884 v h) b29 b85 (neg2 b64) b5 b35 b41 b36
  have b84 : v 84 := u5x3 h.g40.c7382 (neg2 b64) b5 b77 (neg2 b89)
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  exact u4x4 h.g49.c8538 (neg2 b63) b49 b35 (neg2 b84)

theorem d11887 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b33 : v 33 := u6x0 (d11875 v h) b77 b49 (neg2 b34) (neg2 b42) b36
  have b6 : v 6 := u6x0 (d11882 v h) b77 b49 (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b64 : ¬ v 64 := u9x0 (d11886 v h) b5 b35 b41 (neg2 b33) b77 b48 b49 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b85 : ¬ v 85 := u4x3 (d11554 v h) b63 b5 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b29 : v 29 := u4x2 (d11715 v h) b89 (neg2 b50) b36
  have b71 : ¬ v 71 := u4x0 (d11732 v h) (neg2 b50) b89 b36
  have b75 : v 75 := u4x0 (d11741 v h) (neg2 b50) b89 b36
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d11889 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 5 ∨ ¬ v 82 ∨ v 41 ∨ v 56 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u5x2 (d9326 v h) b48 b41 b36 (neg2 b85)
  have b69 : ¬ v 69 := u5x4 h.g21.c3824 (neg2 b85) b36 b56 b41
  exact u4x4 h.g6.c838 (neg2 b82) b5 b62 b69

theorem d11890 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 82 ∨ v 35 ∨ v 41 ∨ ¬ v 6 ∨ v 56 ∨ ¬ v 47 ∨ v 48 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b85 : ¬ v 85 := u7x0 (d11889 v h) b5 (neg2 b82) b41 b56 b48 b36
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b64 : ¬ v 64 := u4x1 (d11734 v h) (neg2 b71) b5 b61
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b29 : v 29 := u4x1 h.g31.c5083 (neg2 b68) b36 b91
  have b43 : v 43 := u4x2 (d11697 v h) (neg2 b50) b36 (neg2 b71)
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d11891 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 89 ∨ ¬ v 64 ∨ v 33 ∨ v 35 ∨ ¬ v 77 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  exact u4x4 h.g49.c8526 (neg2 b63) b49 (neg2 b77) b83

theorem d11892 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 70 ∨ ¬ v 5 ∨ v 84 ∨ ¬ v 6 ∨ ¬ v 47 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : ¬ v 30 := u4x1 h.g0.c73 (neg2 b2) (neg2 b6) (neg2 b34)
  have b44 : ¬ v 44 := u4x1 h.g1.c114 (neg2 b2) (neg2 b5) (neg2 b47)
  exact u4x4 h.g32.c5781 (neg2 b70) b44 b30 b84

theorem d11893 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 79 ∨ v 69 ∨ v 40 ∨ ¬ v 5 ∨ v 33 ∨ v 35 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 77 ∨ v 48 ∨ ¬ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b62 : v 62 := u5x3 h.g17.c3261 (neg2 b82) b33 (neg2 b54) b35
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b55 : v 55 := u5x2 h.g26.c4441 (neg2 b83) b48 (neg2 b63) b69
  have b75 : v 75 := u5x2 h.g44.c7817 (neg2 b55) b41 (neg2 b83) (neg2 b90)
  have b68 : v 68 := u5x4 h.g21.c3748 (neg2 b75) b40 (neg2 b55) (neg2 b62)
  have b91 : v 91 := u4x3 h.g41.c7507 (neg2 b68) b33 b84
  have b14 : v 14 := u4x0 h.g46.c8102 b35 b79 (neg2 b91)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  exact u4x4 h.g9.c1519 (neg2 b83) b13 b12 b69

theorem d11894 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b77 : v 77 := u5x0 (d11887 v h) b49 (neg2 b34) (neg2 b42) b36
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b33 : ¬ v 33 := u11x0 (d11890 v h) (neg2 b82) b35 b41 (neg2 b6) b56 (neg2 b47) b48 b49 (neg2 b34) b36
  have b62 : v 62 := u5x3 h.g17.c3261 (neg2 b82) b33 (neg2 b54) b35
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b5 : v 5 := u4x0 h.g38.c7105 b33 (neg2 b82) b85
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b89 : ¬ v 89 := u4x3 h.g40.c7352 (neg2 b62) b40 b33
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b70 : v 70 := u4x3 h.g22.c3958 (neg2 b90) b41 b56
  have b71 : ¬ v 71 := u9x0 (d11891 v h) b89 (neg2 b64) b33 b35 (neg2 b77) b48 b49 b36
  have b2 : ¬ v 2 := u7x0 (d11892 v h) (neg2 b70) (neg2 b5) b84 (neg2 b6) (neg2 b47) (neg2 b34)
  have b79 : ¬ v 79 := u4x2 h.g31.c5143 b2 b71 b85
  have b63 : ¬ v 63 := u13x0 (d11893 v h) b79 b69 b40 (neg2 b5) b33 b35 b41 (neg2 b6) (neg2 b77) b48 (neg2 b7) b49
  have b86 : ¬ v 86 := u5x0 h.g7.c929 b2 b56 b63 (neg2 b64)
  have b14 : v 14 := u4x0 h.g46.c8103 b35 b79 b49
  have b12 : v 12 := u4x0 h.g38.c7132 b33 (neg2 b82) b86
  exact u4x4 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7) (neg2 b14)

theorem d11895 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 71 ∨ v 41 ∨ v 33 ∨ v 6 ∨ ¬ v 54 ∨ v 56 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b62 : v 62 := u5x3 h.g17.c3261 (neg2 b82) b33 (neg2 b54) b35
  have b5 : v 5 := u4x0 h.g38.c7105 b33 (neg2 b82) b85
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  exact u4x4 h.g19.c3544 b36 b40 b41 b64

theorem d11896 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 85 ∨ v 41 ∨ v 33 ∨ v 6 ∨ ¬ v 54 ∨ v 56 ∨ ¬ v 7 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u4x0 h.g38.c7105 b33 (neg2 b82) b85
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b90 : ¬ v 90 := u4x0 h.g8.c1043 b6 b56 (neg2 b64)
  have b62 : v 62 := u5x3 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b69
  exact u4x4 h.g40.c7351 (neg2 b62) b40 b33 b90

theorem d11897 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 82 ∨ ¬ v 35 ∨ ¬ v 71 ∨ v 41 ∨ v 33 ∨ ¬ v 77 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  have b29 : v 29 := u4x1 h.g28.c4705 (neg2 b54) b36 b89
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b53 : v 53 := u4x1 h.g23.c4095 b46 b48 b49
  have b81 : ¬ v 81 := u5x0 h.g26.c4392 b46 b55 b48 b49
  have b22 : v 22 := u5x1 h.g28.c4669 (neg2 b53) (neg2 b71) b36 b89
  exact u6x6 (d9520 v h) (neg2 b35) (neg2 b43) (neg2 b22) (neg2 b77) (neg2 b29) b81

theorem d11898 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 33 ∨ v 6 ∨ ¬ v 77 ∨ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : v 35 := u11x0 (d11895 v h) (neg2 b71) b41 b33 b6 (neg2 b54) b56 (neg2 b7) b49 (neg2 b42) b36
  have b82 : ¬ v 82 := u10x0 (d11896 v h) b85 b41 b33 b6 (neg2 b54) b56 (neg2 b7) (neg2 b42) b36
  have b40 : v 40 := u10x0 (d11897 v h) b82 (neg2 b35) (neg2 b71) b41 b33 (neg2 b77) b48 b49 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u4x1 (d11735 v h) (neg2 b71) b5 b6
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  exact u4x4 h.g41.c7508 (neg2 b68) b33 b84 (neg2 b89)

theorem d11900 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 62 ∨ v 33 ∨ v 6 ∨ v 56 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  exact u4x4 h.g8.c1043 (neg2 b90) b6 b56 (neg2 b64)

theorem d11901 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : ¬ v 6 := u5x0 (d11894 v h) b49 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b77 : v 77 := u5x0 (d11887 v h) b49 (neg2 b34) (neg2 b42) b36
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b41 : v 41 := u9x0 (d11898 v h) b33 b6 (neg2 b77) b48 (neg2 b7) b49 (neg2 b42) b36
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b62 : v 62 := u5x3 h.g17.c3261 (neg2 b82) b33 (neg2 b54) b35
  have b40 : v 40 := u6x0 (d11900 v h) (neg2 b62) b33 b6 b56 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  exact u5x5 h.g21.c3821 (neg2 b85) b36 b56 (neg2 b62) (neg2 b69)

theorem d11902 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 5 ∨ ¬ v 82 ∨ v 6 ∨ v 56 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b85 : ¬ v 85 := u7x0 (d11889 v h) b5 (neg2 b82) b41 b56 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  exact u5x5 h.g43.c7686 (neg2 b50) b6 b75 b41 b48

theorem d11903 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 40 ∨ v 35 ∨ ¬ v 69 ∨ v 5 ∨ v 6 ∨ v 56 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b61 : v 61 := u5x3 h.g20.c3647 (neg2 b71) b36 b40 (neg2 b69)
  exact u5x5 h.g19.c3497 (neg2 b91) b35 b56 (neg2 b61) (neg2 b68)

theorem d11904 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 82 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u5x0 (d11901 v h) b49 (neg2 b34) (neg2 b42) b36
  have b6 : ¬ v 6 := u5x0 (d11894 v h) b49 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b77 : v 77 := u5x0 (d11887 v h) b49 (neg2 b34) (neg2 b42) b36
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b41 : v 41 := u7x0 (d11902 v h) b5 (neg2 b82) b6 b56 b48 b36
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b71 : ¬ v 71 := u8x0 (d11903 v h) b40 b35 (neg2 b69) b5 b6 b56 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  exact u5x5 h.g21.c3818 (neg2 b85) b36 b56 b63 (neg2 b69)

theorem d11905 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 84 ∨ v 40 ∨ ¬ v 33 ∨ v 6 ∨ v 56 ∨ ¬ v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b70 : v 70 := u4x2 (d11566 v h) b56 b6 (neg2 b85)
  have b64 : ¬ v 64 := u4x0 (d11560 v h) b56 (neg2 b85) b6
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b76 : ¬ v 76 := u4x2 h.g45.c8040 (neg2 b70) b48 b84
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  exact u4x4 (d11640 v h) (neg2 b57) b76 b43 b36

theorem d11906 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 57 ∨ v 35 ∨ v 40 ∨ v 6 ∨ v 48 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b71 : ¬ v 71 := u4x0 (d11633 v h) (neg2 b57) b43 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  exact u6x6 (d10873 v h) (neg2 b50) (neg2 b57) b61 (neg2 b78) b40 b43

theorem d11907 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 82 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 54 ∨ v 56 ∨ ¬ v 47 ∨ v 48 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b43 : v 43 := u8x0 (d11906 v h) (neg2 b57) b35 b40 b6 b48 b49 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b61 : ¬ v 61 := u4x2 h.g15.c3048 b29 (neg2 b54) b35
  have b90 : v 90 := u4x1 (d11625 v h) (neg2 b57) b29 b36
  have b78 : ¬ v 78 := u5x0 h.g16.c3153 b29 (neg2 b54) b62 b35
  have b71 : v 71 := u4x1 h.g42.c7571 b6 b78 (neg2 b90)
  have b69 : ¬ v 69 := u5x4 h.g20.c3647 (neg2 b71) b36 b40 b61
  have b68 : v 68 := u5x4 h.g20.c3646 (neg2 b71) b36 b40 b61
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b91 : v 91 := u4x3 h.g31.c5083 (neg2 b68) b29 b36
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g12.c2367 (neg2 b91) b21 b56 b20

theorem d11908 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u5x0 (d11901 v h) b49 (neg2 b34) (neg2 b42) b36
  have b6 : ¬ v 6 := u5x0 (d11894 v h) b49 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b77 : v 77 := u5x0 (d11887 v h) b49 (neg2 b34) (neg2 b42) b36
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b5 : v 5 := u6x0 (d11904 v h) (neg2 b82) b49 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b84 : ¬ v 84 := u5x3 h.g47.c8286 (neg2 b54) b35 (neg2 b77) b49
  have b85 : ¬ v 85 := u9x0 (d11905 v h) b84 b40 (neg2 b33) b6 b56 (neg2 b47) b48 b36
  have b64 : v 64 := u14x0 (d11907 v h) b40 (neg2 b5) (neg2 b82) (neg2 b33) b6 (neg2 b54) b56 (neg2 b47) b48 (neg2 b7) b49 (neg2 b34) b36
  have b90 : ¬ v 90 := u4x0 h.g8.c1043 b6 b56 (neg2 b64)
  have b76 : ¬ v 76 := u5x2 h.g44.c7878 (neg2 b64) b6 b84 b48
  have b57 : ¬ v 57 := u4x1 (d11643 v h) b76 b36 b90
  have b43 : v 43 := u7x5 (d10971 v h) b57 b40 b6 b85 b36 b49
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d11909 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 34 ∨ v 36 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u5x0 (d11847 v h) b49 b36 (neg2 b42) (neg2 b34)
  have b48 : ¬ v 48 := u5x0 (d11865 v h) b49 (neg2 b34) (neg2 b42) b36
  have b77 : v 77 := u5x0 (d11887 v h) b49 (neg2 b34) (neg2 b42) b36
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b6 : ¬ v 6 := u5x0 (d11894 v h) b49 (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u5x0 (d11901 v h) b49 (neg2 b34) (neg2 b42) b36
  have b82 : ¬ v 82 := u5x0 (d11908 v h) b49 (neg2 b34) (neg2 b42) b36
  have b35 : v 35 := u4x1 h.g47.c8292 (neg2 b54) b82 b49
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  exact u4x4 (d11735 v h) (neg2 b71) (neg2 b64) b5 b6

theorem d11910 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 40 ∨ v 5 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b64 : ¬ v 64 := u5x2 (d11860 v h) b5 b6 b47 b40
  exact u4x4 h.g19.c3544 b36 b40 b41 b64

theorem d11911 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 57 ∨ v 40 ∨ v 5 ∨ v 48 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b76 : v 76 := u5x2 h.g39.c7200 (neg2 b57) b5 b40 b47
  have b70 : v 70 := u5x4 (d10605 v h) b6 (neg2 b71) b36 b5
  exact u4x4 h.g25.c4274 (neg2 b76) b48 b47 (neg2 b70)

end Cached8101.SevenCore
