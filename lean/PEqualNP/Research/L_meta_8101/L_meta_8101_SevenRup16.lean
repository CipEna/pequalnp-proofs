import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup15

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13333 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 ∨ v 78 ∨ ¬ v 29 ∨ ¬ v 48 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d11193 v h) (neg2 b39) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)

theorem d13376 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ v 89 ∨ ¬ v 7 ∨ v 71 ∨ v 40 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 90 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u12x12 (d10557 v h) (neg2 b32) b90 b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) (neg2 b35) b42 (neg2 b36) (neg2 b29)

theorem d13379 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 41 ∨ v 84 ∨ ¬ v 48 ∨ ¬ v 29 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10921 v h) (neg2 b38) (neg2 b68) (neg2 b41) b84 (neg2 b29) (neg2 b36) (neg2 b48)

theorem d13382 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 5 ∨ v 34 ∨ ¬ v 29 ∨ v 70 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10587 v h) (neg2 b89) b71 b34 (neg2 b36) (neg2 b29) b5 b70

theorem d13384 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 89 ∨ v 41 ∨ v 70 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u6x6 (d10960 v h) (neg2 b89) b41 (neg2 b29) b63 (neg2 b36) b70

theorem d13388 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 90 ∨ ¬ v 62 ∨ ¬ v 43 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u6x6 (d10784 v h) (neg2 b46) (neg2 b62) (neg2 b29) b90 (neg2 b36) (neg2 b43)

theorem d13391 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 32 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10549 v h) (neg2 b32) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)

theorem d13393 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 7 ∨ ¬ v 33 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u8x8 (d10554 v h) (neg2 b32) (neg2 b33) (neg2 b7) b71 (neg2 b47) (neg2 b35) (neg2 b36) (neg2 b29)

theorem d13394 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 32 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10876 v h) (neg2 b32) (neg2 b33) b71 (neg2 b29) b85 (neg2 b36) (neg2 b5)

theorem d13414 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 47 ∨ v 49 ∨ ¬ v 43 ∨ ¬ v 42 ∨ ¬ v 29 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u8x8 (d10793 v h) (neg2 b29) (neg2 b56) (neg2 b47) b34 (neg2 b36) (neg2 b42) (neg2 b43) b49

theorem d13418 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 81 ∨ v 43 ∨ ¬ v 91 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u6x6 (d10544 v h) b81 b74 (neg2 b91) b43 (neg2 b42) (neg2 b36)

theorem d13421 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 64 ∨ ¬ v 41 ∨ v 50 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u6x6 (d11040 v h) (neg2 b26) (neg2 b41) b64 (neg2 b40) b50 (neg2 b36)

theorem d13423 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 12 ∨ ¬ v 47 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10941 v h) (neg2 b12) (neg2 b47) b64 (neg2 b40) b50 (neg2 b36) (neg2 b48)

theorem d13427 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 26 ∨ v 50 ∨ v 64 ∨ ¬ v 20 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d11001 v h) (neg2 b26) (neg2 b19) (neg2 b20) b64 b50 (neg2 b40) (neg2 b36)

theorem d13433 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ v 70 ∨ v 42 ∨ ¬ v 29 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10552 v h) b41 b34 (neg2 b76) b42 (neg2 b36) (neg2 b29) b70

theorem d13435 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 32 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10535 v h) (neg2 b32) (neg2 b35) (neg2 b7) b71 b85 (neg2 b36) (neg2 b29)

theorem d13436 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 71 ∨ ¬ v 29 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d10518 v h) (neg2 b32) b71 (neg2 b34) (neg2 b6) b85 (neg2 b36) (neg2 b29)

theorem d13453 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 70 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 85 ∨ ¬ v 40 ∨ ¬ v 82 ∨ v 33 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u10x10 (d11275 v h) (neg2 b82) (neg2 b6) (neg2 b36) b33 (neg2 b85) b47 (neg2 b40) (neg2 b42) (neg2 b5) b70

theorem d13457 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 75 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 34 ∨ ¬ v 50 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u8x8 (d10542 v h) (neg2 b32) b75 b89 (neg2 b50) (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29)

theorem d13476 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 57 ∨ ¬ v 40 ∨ ¬ v 77 ∨ v 50 ∨ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d11117 v h) b21 (neg2 b77) b50 b57 b61 (neg2 b36) (neg2 b40)

theorem d13477 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 76 ∨ v 54 ∨ v 50 ∨ ¬ v 41 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u7x7 (d11144 v h) b21 b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)

theorem d13479 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 43 ∨ ¬ v 42 ∨ v 41 ∨ v 33 ∨ ¬ v 85 ∨ v 49 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u10x10 (d11754 v h) b49 b5 (neg2 b42) (neg2 b85) (neg2 b36) b33 b43 b41 b34 (neg2 b70)

theorem d13480 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 40 ∨ v 35 ∨ ¬ v 77 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b89 : ¬ v 89 := u4x3 h.g41.c7541 (neg2 b69) b40 b33
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  exact u4x4 h.g28.c4702 (neg2 b54) b29 (neg2 b78) b89

theorem d13481 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 83 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b77 : v 77 := u3x0 (d13229 v h) (neg2 b42) b7
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b69 : ¬ v 69 := u5x0 (d13480 v h) b40 b35 (neg2 b77) b7
  have b56 : ¬ v 56 := u4x2 h.g26.c4453 (neg2 b83) b48 b69
  have b85 : ¬ v 85 := u4x1 (d11563 v h) (neg2 b57) b56 b7
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b89 : v 89 := u4x3 h.g28.c4702 (neg2 b54) b29 (neg2 b78)
  have b62 : v 62 := u5x3 h.g16.c3151 (neg2 b78) b29 (neg2 b54) b69
  exact u5x5 (d13117 v h) (neg2 b62) (neg2 b89) b40 b48 (neg2 b83)

theorem d13482 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 83 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : ¬ v 41 := u4x0 (d13481 v h) (neg2 b83) (neg2 b42) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b77 : v 77 := u3x0 (d13229 v h) (neg2 b42) b7
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b56 : ¬ v 56 := u4x2 h.g26.c4453 (neg2 b83) b48 b69
  have b47 : v 47 := u4x2 h.g26.c4462 (neg2 b83) b48 b69
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  have b40 : ¬ v 40 := u4x2 (d13197 v h) (neg2 b47) (neg2 b42) b7
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b57 : v 57 := u4x2 h.g15.c3035 b29 b50 (neg2 b68)
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  exact u4x4 h.g8.c1068 (neg2 b91) b7 b56 (neg2 b57)

theorem d13483 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 69 ∨ v 41 ∨ ¬ v 77 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : ¬ v 89 := u4x0 h.g22.c3950 b40 b41 (neg2 b69)
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  exact u4x4 h.g45.c8066 b7 (neg2 b77) b78 (neg2 b91)

theorem d13484 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b77 : v 77 := u3x0 (d13229 v h) (neg2 b42) b7
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b41 : ¬ v 41 := u4x0 (d13481 v h) (neg2 b83) (neg2 b42) b7
  have b69 : v 69 := u4x0 (d13482 v h) (neg2 b83) (neg2 b42) b7
  have b40 : v 40 := u5x0 (d13483 v h) (neg2 b69) b41 (neg2 b77) b7
  have b47 : ¬ v 47 := u4x0 (d13197 v h) (neg2 b42) (neg2 b40) b7
  have b49 : v 49 := u4x1 h.g25.c4296 (neg2 b77) b47 b61
  have b70 : ¬ v 70 := u4x3 h.g26.c4463 (neg2 b83) b48 b47
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b85 : v 85 := u4x3 h.g45.c8068 b7 (neg2 b77) (neg2 b84)
  exact u9x9 (d13453 v h) b47 b70 (neg2 b6) (neg2 b5) (neg2 b85) (neg2 b40) (neg2 b82) b33 (neg2 b42)

theorem d13487 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b83 : ¬ v 83 := u3x0 (d13484 v h) (neg2 b42) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b77 : v 77 := u3x0 (d13229 v h) (neg2 b42) b7
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b85 : ¬ v 85 := u5x0 h.g18.c3349 b29 b33 b63 b70
  exact u4x4 h.g45.c8068 b7 (neg2 b77) (neg2 b84) b85

theorem d13488 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b77 : v 77 := u3x0 (d13229 v h) (neg2 b42) b7
  have b83 : ¬ v 83 := u3x0 (d13484 v h) (neg2 b42) b7
  have b43 : v 43 := u3x0 (d13487 v h) (neg2 b42) b7
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8526 b49 (neg2 b77) b83
  have b57 : ¬ v 57 := u5x0 h.g48.c8364 b7 (neg2 b77) b83 b49
  have b91 : ¬ v 91 := u4x0 h.g8.c1065 b7 b56 b63
  have b64 : ¬ v 64 := u4x0 (d11711 v h) b91 (neg2 b78) b29
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d13489 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 77 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b82 : v 82 := u4x2 h.g28.c4700 (neg2 b54) b29 (neg2 b85)
  have b55 : ¬ v 55 := u4x2 h.g21.c3801 (neg2 b77) b42 b61
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b70 : ¬ v 70 := u5x4 h.g26.c4418 (neg2 b82) b47 b55 b48
  exact u6x6 (d11024 v h) b33 (neg2 b82) b29 (neg2 b85) b47 b70

theorem d13490 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b40 : v 40 := u4x2 h.g21.c3810 (neg2 b77) b42 b61
  have b49 : v 49 := u4x3 h.g46.c8073 b7 (neg2 b77) b42
  have b55 : ¬ v 55 := u4x2 h.g21.c3801 (neg2 b77) b42 b61
  have b47 : v 47 := u3x0 (d13489 v h) (neg2 b77) b7
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b62 : v 62 := u5x3 h.g7.c875 (neg2 b84) b7 b55 (neg2 b64)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b21 : v 21 := u6x0 (d13476 v h) b57 (neg2 b40) (neg2 b77) b50 b61
  have b20 : ¬ v 20 := u4x0 h.g2.c273 (neg2 b34) (neg2 b21) (neg2 b35)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  exact u4x4 h.g12.c2356 (neg2 b90) b20 b19 b70

theorem d13491 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 90 ∨ v 57 ∨ ¬ v 62 ∨ v 70 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b20 : v 20 := u4x1 h.g12.c2356 (neg2 b90) b19 b70
  have b75 : ¬ v 75 := u4x0 h.g10.c1945 b19 b61 b68
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b15 : v 15 := u4x0 h.g10.c1758 b19 b57 b21
  have b41 : ¬ v 41 := u3x2 (d13241 v h) (neg2 b15) (neg2 b20)
  have b56 : v 56 := u5x2 h.g22.c3957 (neg2 b90) b41 (neg2 b62) b42
  exact u4x4 h.g44.c7848 (neg2 b56) b48 b75 b41

theorem d13492 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 57 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 49 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : ¬ v 15 := u3x0 (d13240 v h) (neg2 b19) (neg2 b40)
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  exact u4x4 h.g10.c1740 b15 b50 b57 b21

theorem d13493 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 47 ∨ ¬ v 40 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b62 : v 62 := u5x3 h.g7.c875 (neg2 b84) b7 b55 (neg2 b64)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b19 : ¬ v 19 := u6x0 (d13492 v h) b57 (neg2 b47) (neg2 b40) (neg2 b49) b50
  have b75 : ¬ v 75 := u4x0 h.g10.c1945 b19 b61 b68
  have b90 : ¬ v 90 := u6x1 (d13491 v h) b19 b57 (neg2 b62) b70 b7
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b56 : ¬ v 56 := u5x2 h.g25.c4258 (neg2 b76) b48 b61 b68
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b20 : v 20 := u5x1 h.g11.c1972 (neg2 b76) b19 b61 b68
  have b91 : ¬ v 91 := u5x0 h.g22.c3982 b42 b56 (neg2 b62) b70
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b59 : ¬ v 59 := u5x0 h.g39.c7267 b19 b33 (neg2 b82) b90
  have b66 : ¬ v 66 := u5x0 h.g41.c7438 b19 b77 (neg2 b82) b91
  have b89 : ¬ v 89 := u4x3 h.g39.c7160 b19 b33 (neg2 b82)
  have b31 : v 31 := u4x0 h.g15.c3097 (neg2 b54) b59 b66
  have b52 : ¬ v 52 := u5x0 h.g47.c8224 b21 b75 b42 b89
  have b45 : ¬ v 45 := u4x1 h.g3.c414 (neg2 b31) (neg2 b35) (neg2 b49)
  exact u4x4 h.g23.c4066 b45 b52 b48 b66

theorem d13494 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 47 ∨ ¬ v 40 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b55 : v 55 := u5x0 (d13493 v h) (neg2 b47) (neg2 b40) b43 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b19 : ¬ v 19 := u6x0 (d13492 v h) b57 (neg2 b47) (neg2 b40) (neg2 b49) b50
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g10.c1945 b19 b61 b68
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b41 : v 41 := u4x1 h.g44.c7821 (neg2 b55) b75 b48
  have b5 : v 5 := u4x0 h.g38.c7103 b33 b78 (neg2 b89)
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d13495 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 40 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b55 : v 55 := u5x0 (d13493 v h) (neg2 b47) (neg2 b40) b43 b7
  have b57 : v 57 := u5x0 (d13494 v h) (neg2 b47) (neg2 b40) b43 b7
  have b5 : v 5 := u4x2 h.g7.c897 (neg2 b84) b7 (neg2 b57)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b90 : ¬ v 90 := u4x0 h.g22.c3969 b41 (neg2 b55) b42
  have b76 : ¬ v 76 := u5x0 h.g21.c3774 b41 (neg2 b55) b61 b42
  exact u5x5 h.g48.c8359 (neg2 b57) b7 b76 b42 b90

theorem d13496 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 47 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b5 : v 5 := u4x2 h.g7.c897 (neg2 b84) b7 (neg2 b57)
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  exact u6x6 (d12317 v h) (neg2 b69) b77 (neg2 b6) b47 (neg2 b5) b48

theorem d13497 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b47 : ¬ v 47 := u4x0 (d13495 v h) (neg2 b40) b43 b7
  have b57 : ¬ v 57 := u4x0 (d13496 v h) b47 b43 b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b71 : ¬ v 71 := u5x0 h.g24.c4138 b43 b47 b48 b68
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b5 : v 5 := u4x0 h.g38.c7086 b71 b78 b47
  have b33 : ¬ v 33 := u6x4 (d12601 v h) (neg2 b34) (neg2 b40) b71 (neg2 b5) b48
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b69 : ¬ v 69 := u6x0 (d12317 v h) b77 (neg2 b6) b47 (neg2 b5) b48
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  exact u5x5 h.g26.c4459 (neg2 b83) b48 b47 (neg2 b63) b69

theorem d13498 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 68 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b40 : ¬ v 40 := u3x0 (d13497 v h) b43 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b76 : ¬ v 76 := u5x0 h.g25.c4267 b48 b47 b61 b68
  have b71 : ¬ v 71 := u5x0 h.g24.c4138 b43 b47 b48 b68
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b56 : ¬ v 56 := u5x0 h.g28.c4735 b43 b75 b82 b89
  exact u4x4 (d11549 v h) b56 b63 (neg2 b85) b7

theorem d13499 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 69 ∨ v 57 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b47 : v 47 := u4x0 (d13498 v h) b68 b43 b7
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b40 : ¬ v 40 := u3x0 (d13497 v h) b43 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b55 : v 55 := u5x2 h.g26.c4441 (neg2 b83) b48 (neg2 b63) b69
  have b56 : ¬ v 56 := u5x2 h.g26.c4450 (neg2 b83) b48 (neg2 b63) b69
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b41 : v 41 := u4x1 h.g44.c7821 (neg2 b55) b75 b48
  have b5 : v 5 := u5x1 h.g41.c7406 (neg2 b64) b33 b40 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7136 b33 b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b15 : v 15 := u5x1 h.g11.c2203 (neg2 b85) b56 b20 b70
  have b8 : v 8 := u5x1 h.g9.c1555 (neg2 b85) b56 b13 b70
  exact u4x4 h.g1.c130 (neg2 b8) (neg2 b15) (neg2 b12) (neg2 b19)

theorem d13500 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 57 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b47 : v 47 := u4x0 (d13498 v h) b68 b43 b7
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u3x0 (d13497 v h) b43 b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b85 : ¬ v 85 := u5x0 (d13499 v h) b69 b57 b43 b7
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b56 : ¬ v 56 := u5x2 h.g24.c4123 (neg2 b71) b43 b61 b68
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b62 : v 62 := u5x3 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b69
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b41 : v 41 := u4x0 (d12812 v h) b40 (neg2 b62) b42
  have b20 : v 20 := u4x1 h.g12.c2338 (neg2 b90) b56 b70
  exact u7x7 (d13122 v h) (neg2 b20) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)

theorem d13501 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b40 : ¬ v 40 := u3x0 (d13497 v h) b43 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  exact u4x4 h.g7.c876 (neg2 b84) b7 b55 b62

theorem d13502 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b40 : ¬ v 40 := u3x0 (d13497 v h) b43 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b91 : ¬ v 91 := u3x0 (d13501 v h) b43 b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b5 : v 5 := u5x1 h.g40.c7387 (neg2 b64) b77 b40 b91
  have b57 : v 57 := u4x1 (d13500 v h) b69 b43 b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b55 : v 55 := u5x2 h.g7.c877 (neg2 b84) b7 (neg2 b57) b69
  have b56 : ¬ v 56 := u4x0 h.g44.c7845 b48 b75 (neg2 b83)
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b85 : ¬ v 85 := u4x1 (d11563 v h) (neg2 b57) b56 b7
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  exact u5x5 h.g28.c4683 (neg2 b54) b29 b75 b82 b43

theorem d13503 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 84 ∨ v 69 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b55 : v 55 := u5x2 h.g7.c874 (neg2 b84) b7 b62 b69
  have b5 : v 5 := u5x2 h.g7.c892 (neg2 b84) b7 b62 b69
  have b49 : v 49 := u4x3 h.g47.c8307 (neg2 b55) b42 b75
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b12 : v 12 := u4x0 h.g38.c7136 b33 b40 (neg2 b89)
  have b47 : v 47 := u4x1 h.g40.c7380 (neg2 b63) b33 b40
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b8 : ¬ v 8 := u4x0 h.g1.c214 (neg2 b43) (neg2 b12) (neg2 b47)
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  exact u4x4 h.g8.c1098 b8 b50 b13 b14

theorem d13504 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 69 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b62 : v 62 := u5x0 (d13503 v h) (neg2 b84) b69 b40 b7
  have b41 : v 41 := u4x0 (d12812 v h) b40 (neg2 b62) b42
  have b89 : ¬ v 89 := u4x0 h.g22.c3948 b40 (neg2 b62) b42
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b91 : ¬ v 91 := u4x0 h.g22.c4002 b42 b40 (neg2 b62)
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b30 : ¬ v 30 := u4x0 h.g3.c388 (neg2 b37) (neg2 b34) (neg2 b41)
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b44 : ¬ v 44 := u3x0 (d13259 v h) (neg2 b37) (neg2 b43)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b78 : v 78 := u4x2 h.g31.c5160 b2 b30 b44
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  exact u4x4 (d11711 v h) (neg2 b64) b91 (neg2 b78) b29

theorem d13505 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 69 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b84 : ¬ v 84 := u4x0 (d13504 v h) b69 b40 b7
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b41 : v 41 := u4x0 (d12812 v h) b40 (neg2 b62) b42
  have b89 : ¬ v 89 := u4x0 h.g22.c3948 b40 (neg2 b62) b42
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b91 : ¬ v 91 := u4x0 h.g22.c4002 b42 b40 (neg2 b62)
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b30 : ¬ v 30 := u4x0 h.g3.c388 (neg2 b37) (neg2 b34) (neg2 b41)
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b44 : ¬ v 44 := u3x0 (d13259 v h) (neg2 b37) (neg2 b43)
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b57 : ¬ v 57 := u5x0 h.g32.c5430 b2 b30 b83 b44
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d13506 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 89 ∨ v 55 ∨ v 62 ∨ v 84 ∨ v 69 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b5 : v 5 := u5x3 (d10391 v h) (neg2 b57) b68 b78 b70
  have b85 : ¬ v 85 := u4x2 (d11623 v h) b83 (neg2 b57) b29
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  exact u5x5 h.g28.c4690 (neg2 b54) b29 (neg2 b71) b82 b89

theorem d13507 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 55 ∨ v 62 ∨ v 84 ∨ v 69 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b91 : v 91 := u7x0 (d13506 v h) b89 b55 b62 b84 b69 b7
  have b71 : v 71 := u4x1 h.g45.c8057 b7 b78 (neg2 b91)
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  exact u5x5 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62 b69

theorem d13508 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 55 ∨ v 69 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b84 : ¬ v 84 := u4x0 (d13504 v h) b69 b40 b7
  have b62 : ¬ v 62 := u4x0 (d13505 v h) b69 b40 b7
  have b89 : v 89 := u6x0 (d13507 v h) b55 b62 b84 b69 b7
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b71 : v 71 := u4x1 h.g45.c8057 b7 b78 (neg2 b91)
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b82 : ¬ v 82 := u5x0 h.g17.c3259 b33 (neg2 b54) b62 b69
  have b47 : v 47 := u4x1 h.g40.c7380 (neg2 b63) b33 b40
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b21 : ¬ v 21 := u7x2 (d11765 v h) (neg2 b26) (neg2 b19) b56 (neg2 b6) (neg2 b5) (neg2 b91)
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  exact u4x4 h.g10.c1740 b15 b50 b57 b21

theorem d13509 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 69 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b62 : ¬ v 62 := u4x0 (d13505 v h) b69 b40 b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b84 : ¬ v 84 := u4x0 (d13504 v h) b69 b40 b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b89 : v 89 := u6x0 (d13507 v h) b55 b62 b84 b69 b7
  have b91 : ¬ v 91 := u5x0 (d13508 v h) b55 b69 b40 b7
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b5 : v 5 := u5x3 (d10391 v h) (neg2 b57) b68 b78 b70
  have b90 : v 90 := u4x3 (d11624 v h) b83 (neg2 b57) b29
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  exact u4x4 h.g12.c2338 (neg2 b90) b20 b56 b70

theorem d13510 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b84 : ¬ v 84 := u4x0 (d13504 v h) b69 b40 b7
  have b55 : v 55 := u4x0 (d13509 v h) b69 b40 b7
  have b89 : v 89 := u4x3 h.g47.c8305 (neg2 b55) b42 b75
  have b91 : ¬ v 91 := u4x3 h.g47.c8306 (neg2 b55) b42 b75
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b5 : v 5 := u4x1 h.g8.c1032 (neg2 b89) (neg2 b57) b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b47 : v 47 := u4x1 h.g40.c7380 (neg2 b63) b33 b40
  have b12 : v 12 := u4x0 h.g38.c7136 b33 b40 (neg2 b89)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b8 : ¬ v 8 := u4x0 h.g1.c214 (neg2 b43) (neg2 b12) (neg2 b47)
  exact u4x4 h.g8.c1096 b8 b50 b13 b64

theorem d13511 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b69 : v 69 := u3x0 (d13510 v h) b40 b7
  have b91 : v 91 := u4x3 h.g41.c7522 (neg2 b69) b40 b77
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b89 : ¬ v 89 := u4x3 h.g41.c7523 (neg2 b69) b40 b77
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b68 : ¬ v 68 := u5x4 h.g16.c3251 (neg2 b82) b33 b55 b62
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b56 : v 56 := u4x2 h.g8.c1068 (neg2 b91) b7 (neg2 b57)
  have b76 : v 76 := u5x2 h.g48.c8360 (neg2 b57) b7 b42 (neg2 b91)
  exact u5x5 h.g25.c4258 (neg2 b76) b48 (neg2 b56) b61 b68

theorem d13512 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b69 : v 69 := u3x0 (d13510 v h) b40 b7
  have b91 : v 91 := u4x3 h.g41.c7522 (neg2 b69) b40 b77
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b35 : v 35 := u4x1 h.g46.c8081 b7 b42 (neg2 b91)
  have b41 : v 41 := u4x1 h.g45.c8010 (neg2 b69) b77 b48
  have b57 : ¬ v 57 := u3x0 (d13511 v h) b40 b7
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b66 : ¬ v 66 := u5x0 h.g44.c7923 b20 b77 b84 b48
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b89 : ¬ v 89 := u4x3 h.g41.c7523 (neg2 b69) b40 b77
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b49 : v 49 := u5x1 h.g47.c8332 (neg2 b56) b75 b42 b89
  have b45 : v 45 := u4x0 h.g23.c4075 (neg2 b56) b48 b66
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b31 : ¬ v 31 := u4x0 h.g3.c414 (neg2 b45) (neg2 b35) (neg2 b49)
  exact u4x4 h.g33.c6001 (neg2 b54) b31 b38 b89

theorem d13513 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b69 : v 69 := u3x0 (d13510 v h) b40 b7
  have b91 : v 91 := u4x3 h.g41.c7522 (neg2 b69) b40 b77
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b35 : v 35 := u4x1 h.g46.c8081 b7 b42 (neg2 b91)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b41 : v 41 := u4x1 h.g45.c8010 (neg2 b69) b77 b48
  have b57 : ¬ v 57 := u3x0 (d13511 v h) b40 b7
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b56 : ¬ v 56 := u3x0 (d13512 v h) b40 b7
  have b21 : v 21 := u4x1 h.g12.c2367 (neg2 b91) b56 b20
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b89 : ¬ v 89 := u4x3 h.g41.c7523 (neg2 b69) b40 b77
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b68 : ¬ v 68 := u5x4 h.g16.c3251 (neg2 b82) b33 b55 b62
  have b47 : v 47 := u4x3 h.g41.c7524 (neg2 b69) b40 b77
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  exact u5x5 h.g10.c1837 (neg2 b71) b15 b19 b61 b68

theorem d13514 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b69 : v 69 := u3x0 (d13510 v h) b40 b7
  have b47 : v 47 := u4x3 h.g41.c7524 (neg2 b69) b40 b77
  have b41 : v 41 := u4x1 h.g45.c8010 (neg2 b69) b77 b48
  have b91 : v 91 := u4x3 h.g41.c7522 (neg2 b69) b40 b77
  have b35 : v 35 := u4x1 h.g46.c8081 b7 b42 (neg2 b91)
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b57 : ¬ v 57 := u3x0 (d13511 v h) b40 b7
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b49 : ¬ v 49 := u3x0 (d13513 v h) b40 b7
  have b76 : v 76 := u5x2 h.g49.c8522 (neg2 b63) b49 b42 (neg2 b91)
  have b80 : v 80 := u4x2 h.g42.c7635 b20 (neg2 b76) b48
  have b45 : v 45 := u5x1 h.g25.c4365 (neg2 b80) b55 b48 b49
  have b3 : v 3 := u5x1 h.g6.c768 (neg2 b80) b55 b62 b7
  exact u4x4 h.g1.c118 (neg2 b3) (neg2 b45) (neg2 b5) (neg2 b47)

theorem d13516 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b40 : v 40 := u2x0 (d13514 v h) b7
  have b47 : ¬ v 47 := u3x2 (d13243 v h) (neg2 b40) (neg2 b43)
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b69 : ¬ v 69 := u6x0 (d12317 v h) b77 (neg2 b6) b47 (neg2 b5) b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  exact u4x4 h.g18.c3457 (neg2 b89) b33 b63 b70

theorem d13517 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b71 : ¬ v 71 := u2x0 (d13516 v h) b7
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b40 : v 40 := u2x0 (d13514 v h) b7
  have b47 : ¬ v 47 := u3x2 (d13243 v h) (neg2 b40) (neg2 b43)
  have b77 : ¬ v 77 := u2x0 (d13490 v h) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b69 : ¬ v 69 := u6x0 (d12317 v h) b77 (neg2 b6) b47 (neg2 b5) b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  exact u4x4 h.g40.c7374 (neg2 b63) b47 b33 b83

theorem d13518 (v : Nat → Prop) (h : Inputs v) : v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected z
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b42 : ¬ v 42 := u2x0 (d13488 v h) b7
  have b43 : v 43 := u2x0 (d13502 v h) b7
  have b40 : v 40 := u2x0 (d13514 v h) b7
  have b47 : ¬ v 47 := u3x2 (d13243 v h) (neg2 b40) (neg2 b43)
  have b71 : ¬ v 71 := u2x0 (d13516 v h) b7
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b5 : ¬ v 5 := u2x0 (d13517 v h) b7
  have b57 : ¬ v 57 := u4x0 (d11651 v h) b5 b7 (neg2 b85)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  exact u4x4 (d11711 v h) (neg2 b64) b91 (neg2 b78) b29

theorem d13519 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 33 ∨ ¬ v 63 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b49 : v 49 := u4x3 h.g26.c4464 (neg2 b83) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g26.c4463 (neg2 b83) b48 b47
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7107 b5 b33 b47
  have b40 : v 40 := u4x2 h.g38.c7110 b5 b33 b47
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b43 : v 43 := u4x2 (d10388 v h) (neg2 b78) b35 b29
  have b62 : v 62 := u5x3 h.g16.c3162 (neg2 b78) b29 b33 b35
  have b89 : ¬ v 89 := u4x0 h.g8.c1030 b5 (neg2 b57) b70
  have b85 : ¬ v 85 := u4x2 (d11658 v h) (neg2 b57) b5 b70
  have b90 : v 90 := u4x2 (d11718 v h) (neg2 b57) (neg2 b78) b29
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b68 : ¬ v 68 := u4x0 h.g31.c5080 b29 (neg2 b78) b91
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b75 : ¬ v 75 := u5x0 h.g24.c4228 b47 b54 b48 b68
  have b41 : v 41 := u5x0 (d12381 v h) b54 (neg2 b69) b48 b42
  have b80 : ¬ v 80 := u8x0 (d12411 v h) b71 (neg2 b6) (neg2 b63) (neg2 b7) b85 (neg2 b34) (neg2 b49)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b19 : v 19 := u4x0 h.g39.c7158 b33 b80 b47
  have b20 : v 20 := u4x1 h.g12.c2338 (neg2 b90) b56 b70
  exact u4x4 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b20) (neg2 b41)

theorem d13520 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 85 ∨ ¬ v 89 ∨ v 2 ∨ v 91 ∨ ¬ v 29 ∨ ¬ v 49 ∨ ¬ v 69 ∨ ¬ v 40 ∨ v 33 ∨ ¬ v 63 ∨ ¬ v 34 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b80 : ¬ v 80 := u8x0 (d12411 v h) b71 (neg2 b6) (neg2 b63) (neg2 b7) b85 (neg2 b34) (neg2 b49)
  have b32 : ¬ v 32 := u6x0 (d13436 v h) b71 (neg2 b29) b85 (neg2 b6) (neg2 b34)
  have b37 : v 37 := u4x2 h.g31.c5146 b2 b71 b85
  have b79 : ¬ v 79 := u4x2 h.g31.c5143 b2 b71 b85
  have b39 : v 39 := u4x1 h.g38.c7054 (neg2 b69) b32 b91
  have b30 : v 30 := u9x4 (d12784 v h) (neg2 b89) b79 b80 b32 (neg2 b39) (neg2 b37) b33 (neg2 b40)
  exact u3x3 (d13249 v h) (neg2 b30) (neg2 b37) (neg2 b29)

theorem d13521 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 15 ∨ v 61 ∨ ¬ v 54 ∨ v 91 ∨ ¬ v 43 ∨ v 76 ∨ v 33 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  have b66 : ¬ v 66 := u5x0 h.g30.c5017 b15 (neg2 b71) (neg2 b78) b91
  have b87 : v 87 := u4x3 h.g27.c4531 b15 (neg2 b71) (neg2 b78)
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b62 : v 62 := u5x3 h.g17.c3314 (neg2 b84) b35 (neg2 b54) (neg2 b68)
  have b45 : v 45 := u4x0 h.g23.c4084 b47 b48 b66
  have b38 : v 38 := u4x1 h.g34.c6200 (neg2 b62) b76 (neg2 b87)
  exact u3x3 (d13248 v h) (neg2 b45) (neg2 b38) (neg2 b43)

theorem d13522 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 63 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b40 : v 40 := u4x2 h.g38.c7110 b5 b33 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7107 b5 b33 b47
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g26.c4463 (neg2 b83) b48 b47
  have b49 : v 49 := u4x3 h.g26.c4464 (neg2 b83) b48 b47
  have b29 : v 29 := u8x0 (d13519 v h) b33 (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b43 : v 43 := u4x1 h.g30.c4929 (neg2 b63) b76 (neg2 b78)
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b19 : v 19 := u7x0 (d12396 v h) (neg2 b6) b70 (neg2 b89) (neg2 b7) b61 (neg2 b77)
  have b15 : ¬ v 15 := u3x0 (d13240 v h) (neg2 b19) (neg2 b40)
  have b71 : ¬ v 71 := u12x0 (d13521 v h) b15 b61 (neg2 b54) b91 (neg2 b43) b76 b33 b5 b35 b48 b47
  have b85 : v 85 := u13x1 (d13520 v h) b71 (neg2 b89) b2 b91 (neg2 b29) (neg2 b49) (neg2 b69) (neg2 b40) b33 (neg2 b63) (neg2 b34) (neg2 b6)
  have b73 : v 73 := u4x1 h.g27.c4523 b15 (neg2 b78) (neg2 b85)
  have b59 : ¬ v 59 := u5x0 h.g29.c4820 b15 b76 (neg2 b78) (neg2 b85)
  have b38 : v 38 := u4x1 h.g34.c6397 (neg2 b69) (neg2 b73) b91
  have b31 : v 31 := u4x0 h.g15.c3108 b33 b59 b35
  exact u3x3 (d13245 v h) (neg2 b31) (neg2 b38) (neg2 b29)

theorem d13523 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 63 ∨ v 5 ∨ ¬ v 34 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b42 : v 42 := u4x3 h.g21.c3789 (neg2 b76) b41 b40
  have b49 : v 49 := u4x3 h.g25.c4275 (neg2 b76) b48 b47
  have b70 : ¬ v 70 := u4x0 h.g45.c8046 b48 (neg2 b76) b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  exact u5x5 h.g30.c4933 (neg2 b63) b43 (neg2 b71) b83 b90

theorem d13525 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 83 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 34 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b44 : ¬ v 44 := u4x1 h.g1.c116 (neg2 b2) (neg2 b7) (neg2 b49)
  have b30 : ¬ v 30 := u4x1 h.g0.c73 (neg2 b2) (neg2 b6) (neg2 b34)
  exact u4x4 h.g32.c5592 (neg2 b63) b44 b30 b83

theorem d13526 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ v 2 ∨ v 42 ∨ v 69 ∨ ¬ v 76 ∨ v 40 ∨ ¬ v 33 ∨ v 5 ∨ ¬ v 34 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : v 41 := u4x1 h.g21.c3789 (neg2 b76) b40 b42
  have b30 : v 30 := u4x1 h.g31.c5158 b2 b78 b85
  have b72 : ¬ v 72 := u4x1 h.g31.c5149 b2 b78 b85
  have b37 : ¬ v 37 := u4x1 h.g3.c388 (neg2 b30) (neg2 b34) (neg2 b41)
  have b12 : v 12 := u4x0 h.g38.c7119 b72 b40 b47
  have b62 : ¬ v 62 := u4x2 h.g19.c3570 b37 b40 b42
  have b13 : ¬ v 13 := u4x2 h.g1.c187 (neg2 b12) (neg2 b33) (neg2 b34)
  have b79 : ¬ v 79 := u5x0 h.g6.c757 b2 b5 b62 b69
  exact u4x4 h.g42.c7608 b13 (neg2 b76) b79 b48

theorem d13527 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 42 ∨ v 69 ∨ ¬ v 68 ∨ ¬ v 71 ∨ v 40 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u4x0 (d11576 v h) (neg2 b78) b69 b5
  have b91 : v 91 := u5x4 h.g31.c5071 (neg2 b68) b29 (neg2 b71) (neg2 b78)
  exact u4x4 h.g22.c4002 (neg2 b91) b42 b40 (neg2 b62)

theorem d13528 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 40 ∨ ¬ v 63 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b70 : ¬ v 70 := u5x4 h.g25.c4271 (neg2 b76) b48 b47 (neg2 b63)
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b49 : v 49 := u4x3 h.g25.c4275 (neg2 b76) b48 b47
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b33 : v 33 := u7x0 (d13522 v h) (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u7x0 (d13523 v h) (neg2 b33) (neg2 b63) b5 (neg2 b34) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b43 : v 43 := u4x1 h.g30.c4944 (neg2 b63) b29 b83
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b2 : ¬ v 2 := u6x0 (d13525 v h) b83 (neg2 b49) (neg2 b63) (neg2 b34) (neg2 b6)
  have b78 : ¬ v 78 := u8x0 (d13527 v h) b42 b69 (neg2 b68) (neg2 b71) b40 b29 b5
  have b85 : v 85 := u12x1 (d13526 v h) b78 b2 b42 b69 (neg2 b76) b40 (neg2 b33) b5 (neg2 b34) b48 b47
  have b50 : ¬ v 50 := u4x3 (d11717 v h) (neg2 b85) b29 b82
  have b57 : ¬ v 57 := u4x0 (d11658 v h) b5 (neg2 b85) b70
  exact u4x4 h.g15.c3036 b29 b50 b57 b35

theorem d13529 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 61 ∨ ¬ v 68 ∨ v 75 ∨ v 29 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b56 : v 56 := u5x2 h.g17.c3335 (neg2 b85) b29 (neg2 b61) (neg2 b68)
  exact u4x4 h.g44.c7845 (neg2 b56) b48 b75 (neg2 b83)

theorem d13530 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 57 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 33 ∨ ¬ v 34 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u4x0 h.g42.c7638 (neg2 b76) (neg2 b83) b48
  have b27 : v 27 := u4x0 h.g43.c7665 (neg2 b76) (neg2 b83) b48
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  have b15 : ¬ v 15 := u3x0 (d13241 v h) (neg2 b20) (neg2 b41)
  have b26 : ¬ v 26 := u4x0 h.g3.c334 (neg2 b33) (neg2 b27) (neg2 b34)
  have b22 : ¬ v 22 := u3x0 (d13235 v h) (neg2 b27) (neg2 b41)
  exact u7x7 (d13071 v h) b57 b22 b26 b15 b19 (neg2 b27) (neg2 b20)

theorem d13531 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 64 ∨ v 57 ∨ ¬ v 89 ∨ ¬ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u4x0 h.g10.c1756 b19 b57 b64
  have b20 : v 20 := u4x2 h.g12.c2329 (neg2 b89) b19 b70
  exact u3x3 (d13241 v h) (neg2 b15) (neg2 b20) (neg2 b41)

theorem d13532 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 63 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : v 33 := u7x0 (d13522 v h) (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u7x0 (d13523 v h) (neg2 b33) (neg2 b63) b5 (neg2 b34) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b49 : v 49 := u4x3 h.g25.c4275 (neg2 b76) b48 b47
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b70 : ¬ v 70 := u5x4 h.g25.c4271 (neg2 b76) b48 b47 (neg2 b63)
  have b69 : v 69 := u8x0 (d13528 v h) b40 (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b41 : v 41 := u4x1 h.g21.c3788 (neg2 b76) b40 (neg2 b69)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b61 : v 61 := u5x3 h.g21.c3809 (neg2 b77) b42 b40 (neg2 b69)
  have b62 : ¬ v 62 := u5x3 h.g21.c3812 (neg2 b77) b42 b40 (neg2 b69)
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b78 : ¬ v 78 := u4x2 h.g31.c5080 (neg2 b68) b29 b91
  have b84 : v 84 := u4x2 h.g31.c5077 (neg2 b68) b29 b91
  have b55 : v 55 := u4x2 h.g17.c3309 (neg2 b84) b35 (neg2 b61)
  have b89 : v 89 := u5x4 h.g47.c8311 (neg2 b55) b42 (neg2 b77) (neg2 b84)
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b85 : ¬ v 85 := u6x0 (d13529 v h) (neg2 b61) (neg2 b68) b75 b29 b48
  have b83 : ¬ v 83 := u7x0 (d13530 v h) b57 (neg2 b41) (neg2 b76) (neg2 b33) (neg2 b34) b48
  have b2 : ¬ v 2 := u6x0 (d13525 v h) b83 (neg2 b49) (neg2 b63) (neg2 b34) (neg2 b6)
  have b30 : v 30 := u4x1 h.g31.c5158 b2 b78 b85
  have b72 : ¬ v 72 := u4x1 h.g31.c5149 b2 b78 b85
  have b37 : ¬ v 37 := u4x1 h.g3.c388 (neg2 b30) (neg2 b34) (neg2 b41)
  have b12 : v 12 := u4x0 h.g38.c7119 b72 b40 b47
  have b58 : v 58 := u4x2 h.g19.c3566 b37 b40 (neg2 b69)
  have b86 : ¬ v 86 := u5x4 h.g32.c5228 (neg2 b50) b2 b75 b37
  have b13 : ¬ v 13 := u4x2 h.g1.c187 (neg2 b12) (neg2 b33) (neg2 b34)
  have b14 : v 14 := u4x1 h.g9.c1338 (neg2 b77) b54 (neg2 b58)
  have b79 : v 79 := u4x2 h.g42.c7606 b13 (neg2 b76) b86
  have b64 : ¬ v 64 := u5x4 h.g6.c758 (neg2 b79) b2 b5 b62
  have b19 : v 19 := u6x0 (d13531 v h) b64 b57 (neg2 b89) (neg2 b41) b70
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g1.c146 (neg2 b12) (neg2 b19) (neg2 b14)
  exact u4x4 h.g11.c1989 (neg2 b77) b21 b54 b20

theorem d13533 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 82 ∨ ¬ v 49 ∨ ¬ v 77 ∨ v 41 ∨ v 29 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b43 : v 43 := u4x3 (d11540 v h) b29 (neg2 b50) b82
  have b42 : v 42 := u4x1 h.g21.c3798 (neg2 b77) b54 b41
  exact u3x3 (d13242 v h) (neg2 b49) (neg2 b43) (neg2 b42)

theorem d13534 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 63 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : v 33 := u7x0 (d13522 v h) (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b40 : v 40 := u7x0 (d13532 v h) (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b29 : ¬ v 29 := u7x0 (d13523 v h) (neg2 b33) (neg2 b63) b5 (neg2 b34) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b83 : v 83 := u4x3 h.g40.c7356 (neg2 b63) b47 b76
  have b82 : ¬ v 82 := u4x3 h.g40.c7359 (neg2 b63) b47 b76
  have b70 : ¬ v 70 := u4x3 h.g26.c4463 (neg2 b83) b48 b47
  have b57 : v 57 := u7x0 (d13533 v h) b82 (neg2 b49) (neg2 b77) b41 b29 b35
  have b89 : ¬ v 89 := u4x0 h.g8.c1030 b5 (neg2 b57) b70
  have b85 : ¬ v 85 := u4x2 (d11658 v h) (neg2 b57) b5 b70
  have b50 : ¬ v 50 := u4x1 (d11716 v h) b89 b82 b29
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b21 : v 21 := u9x4 (d12001 v h) b89 (neg2 b77) (neg2 b69) b82 (neg2 b40) b41 (neg2 b33) b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b42 : v 42 := u4x1 h.g21.c3798 (neg2 b77) b54 b41
  have b15 : ¬ v 15 := u3x0 (d13234 v h) (neg2 b21) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b80 : v 80 := u4x2 h.g27.c4539 b15 b29 b43
  have b64 : v 64 := u4x3 h.g10.c1762 b15 b19 b20
  have b71 : v 71 := u8x1 (d12411 v h) (neg2 b80) (neg2 b6) (neg2 b63) (neg2 b7) b85 (neg2 b34) (neg2 b49)
  exact u4x4 (d11734 v h) (neg2 b71) (neg2 b64) b5 b61

theorem d13535 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b33 : v 33 := u7x0 (d13522 v h) (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u7x0 (d13523 v h) (neg2 b33) (neg2 b63) b5 (neg2 b34) b48 b47
  have b40 : v 40 := u7x0 (d13532 v h) (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b69 : ¬ v 69 := u7x0 (d13534 v h) (neg2 b63) b5 (neg2 b34) (neg2 b6) b48 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b43 : v 43 := u4x1 h.g30.c4944 (neg2 b63) b29 b83
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b49 : v 49 := u4x1 h.g49.c8535 (neg2 b63) b35 b83
  have b90 : ¬ v 90 := u6x2 (d11995 v h) b83 (neg2 b63) b41 b48 b47
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  exact u4x4 h.g15.c3044 b29 (neg2 b54) b57 (neg2 b68)

theorem d13536 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 89 ∨ v 70 ∨ ¬ v 76 ∨ v 82 ∨ v 83 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b13 : v 13 := u4x0 h.g42.c7614 (neg2 b76) b41 b48
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b58 : ¬ v 58 := u5x0 h.g48.c8398 b14 b35 b83 b90
  have b51 : ¬ v 51 := u5x0 h.g47.c8209 b14 b35 b82 b89
  have b16 : v 16 := u4x0 h.g10.c1767 b51 b58 b21
  have b30 : v 30 := u4x0 h.g15.c3063 b51 b58 b35
  exact u4x4 h.g2.c262 (neg2 b16) (neg2 b30) (neg2 b20) (neg2 b34)

theorem d13537 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 69 ∨ ¬ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : ¬ v 63 := u6x0 (d13535 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b91 : ¬ v 91 := u5x0 h.g18.c3494 b35 b56 b63 (neg2 b68)
  have b89 : ¬ v 89 := u5x0 h.g8.c1009 b5 b56 b63 b70
  have b41 : v 41 := u9x0 (d13536 v h) b89 b70 (neg2 b76) b82 b83 (neg2 b34) (neg2 b6) b48
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b78 : ¬ v 78 := u4x2 h.g31.c5080 (neg2 b68) b29 b91
  exact u4x4 h.g38.c7104 b5 b33 b78 b47

theorem d13538 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 57 ∨ ¬ v 40 ∨ v 35 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  exact u4x4 h.g15.c3054 b29 b33 b57 b35

theorem d13539 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 62 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 41 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : v 42 := u7x2 (d10172 v h) b90 b48 b41 (neg2 b7) (neg2 b62) (neg2 b6)
  have b46 : ¬ v 46 := u5x0 (d13388 v h) b90 (neg2 b62) (neg2 b43) (neg2 b29)
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  exact u4x4 h.g24.c4113 b46 b47 b48 b49

theorem d13540 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 90 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 61 ∨ ¬ v 78 ∨ v 41 ∨ v 57 ∨ v 82 ∨ v 69 ∨ ¬ v 40 ∨ v 5 ∨ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b49 : v 49 := u4x1 h.g47.c8346 (neg2 b56) b35 b82
  have b64 : ¬ v 64 := u4x3 h.g5.c650 (neg2 b75) b5 b61
  have b19 : v 19 := u7x0 (d12416 v h) (neg2 b43) b64 b61 (neg2 b75) b57 (neg2 b49)
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b15 : ¬ v 15 := u3x0 (d13240 v h) (neg2 b19) (neg2 b40)
  have b59 : ¬ v 59 := u5x3 h.g11.c2011 (neg2 b78) b15 b55 b69
  have b52 : ¬ v 52 := u4x1 h.g10.c1747 b15 b57 b64
  have b38 : v 38 := u4x0 h.g19.c3576 b52 b59 b42
  have b31 : v 31 := u4x0 h.g15.c3090 b52 b59 b35
  exact u3x3 (d13245 v h) (neg2 b31) (neg2 b38) (neg2 b29)

theorem d13541 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 41 ∨ v 57 ∨ v 69 ∨ ¬ v 40 ∨ v 63 ∨ v 5 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b43 : v 43 := u5x1 h.g25.c4327 (neg2 b78) b47 b48 b69
  have b62 : v 62 := u4x0 (d11576 v h) (neg2 b78) b69 b5
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b90 : v 90 := u8x0 (d13539 v h) (neg2 b62) (neg2 b43) (neg2 b29) b41 (neg2 b6) b48 b47
  have b70 : v 70 := u14x0 (d13540 v h) (neg2 b90) (neg2 b43) (neg2 b29) b61 (neg2 b78) b41 b57 b82 b69 (neg2 b40) b5 b35 b48
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  exact u4x4 h.g21.c3792 (neg2 b77) b42 b54 b61

theorem d13542 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b63 : ¬ v 63 := u6x0 (d13535 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b76 : ¬ v 76 := u8x0 (d13537 v h) b69 (neg2 b40) b5 (neg2 b34) (neg2 b6) b48 b47
  have b57 : ¬ v 57 := u5x0 h.g39.c7194 b5 b76 b83 b47
  have b41 : ¬ v 41 := u5x0 (d13538 v h) b57 (neg2 b40) b35 (neg2 b34)
  have b33 : v 33 := u11x0 (d13541 v h) b41 b57 b69 (neg2 b40) b63 b5 b35 (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b70 : v 70 := u4x3 h.g8.c1027 (neg2 b89) b5 b63
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  exact u7x7 (d13533 v h) b57 b82 (neg2 b49) (neg2 b77) b41 b29 b35

theorem d13543 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 29 ∨ v 41 ∨ ¬ v 69 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b82 : v 82 := u7x1 (d13533 v h) b57 (neg2 b49) (neg2 b77) b41 b29 b35
  have b42 : v 42 := u5x4 (d12381 v h) b41 b54 (neg2 b69) b48
  have b75 : ¬ v 75 := u4x1 h.g38.c7098 b5 (neg2 b82) b47
  have b71 : v 71 := u4x1 h.g38.c7089 b5 (neg2 b82) b47
  have b70 : ¬ v 70 := u4x3 h.g26.c4436 (neg2 b82) b47 b48
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b68 : v 68 := u5x4 h.g24.c4138 (neg2 b71) b43 b47 b48
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b61 : v 61 := u4x3 (d11734 v h) (neg2 b71) (neg2 b64) b5
  exact u5x5 h.g48.c8473 (neg2 b61) b35 (neg2 b77) (neg2 b84) b90

theorem d13544 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 41 ∨ ¬ v 69 ∨ ¬ v 40 ∨ v 63 ∨ v 5 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b57 : v 57 := u8x0 (d13543 v h) b29 b41 (neg2 b69) b5 b35 b48 b47
  have b82 : ¬ v 82 := u5x3 h.g39.c7197 (neg2 b57) b5 b76 b47
  have b83 : v 83 := u5x3 h.g39.c7194 (neg2 b57) b5 b76 b47
  have b70 : ¬ v 70 := u4x3 h.g26.c4463 (neg2 b83) b48 b47
  have b85 : ¬ v 85 := u4x3 (d11554 v h) b63 b5 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b50 : ¬ v 50 := u4x1 (d11716 v h) b89 b82 b29
  have b21 : v 21 := u9x4 (d12001 v h) b89 (neg2 b77) (neg2 b69) b82 (neg2 b40) b41 (neg2 b33) b35
  have b42 : v 42 := u5x4 (d12381 v h) b41 b54 (neg2 b69) b48
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b15 : ¬ v 15 := u3x0 (d13234 v h) (neg2 b21) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b64 : v 64 := u4x3 h.g10.c1762 b15 b19 b20
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b71 : ¬ v 71 := u4x0 (d11734 v h) (neg2 b64) b5 b61
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d13545 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b69 : v 69 := u7x0 (d13542 v h) (neg2 b40) b5 (neg2 b34) (neg2 b6) b48 b47
  have b63 : ¬ v 63 := u6x0 (d13535 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b33 : ¬ v 33 := u10x0 (d13544 v h) b41 (neg2 b69) (neg2 b40) b63 b5 b35 (neg2 b6) b48 b47
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7107 b5 b33 b47
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b42 : v 42 := u5x4 (d12381 v h) b41 b54 (neg2 b69) b48
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b70 : ¬ v 70 := u5x4 h.g25.c4328 (neg2 b78) b43 b47 b48
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b29 : v 29 := u4x3 (d10388 v h) (neg2 b78) b35 b43
  have b71 : ¬ v 71 := u4x1 (d11695 v h) (neg2 b64) b43 (neg2 b78)
  have b85 : ¬ v 85 := u4x3 (d11554 v h) b63 b5 b70
  have b84 : v 84 := u5x3 h.g40.c7401 (neg2 b64) b5 b33 b47
  have b32 : ¬ v 32 := u6x0 (d13436 v h) b71 (neg2 b29) b85 (neg2 b6) (neg2 b34)
  have b61 : ¬ v 61 := u4x3 h.g17.c3327 (neg2 b84) b35 b33
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  have b22 : v 22 := u5x1 h.g29.c4848 (neg2 b60) b76 (neg2 b78) b43
  exact u3x3 (d13257 v h) (neg2 b22) (neg2 b28) (neg2 b42)

theorem d13546 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b63 : ¬ v 63 := u6x0 (d13535 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b69 : v 69 := u7x0 (d13542 v h) (neg2 b40) b5 (neg2 b34) (neg2 b6) b48 b47
  have b41 : v 41 := u7x0 (d13545 v h) (neg2 b40) b5 (neg2 b34) (neg2 b6) b48 b47
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b57 : v 57 := u5x1 (d13538 v h) (neg2 b41) (neg2 b40) b35 (neg2 b34)
  have b89 : ¬ v 89 := u7x0 (d12387 v h) b33 b5 (neg2 b57) b35 b48 b42
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7107 b5 b33 b47
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b43 : v 43 := u4x3 (d11544 v h) (neg2 b57) (neg2 b78) b29
  have b64 : ¬ v 64 := u4x0 (d11740 v h) (neg2 b57) (neg2 b78) b5
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b50 : ¬ v 50 := u4x3 (d11537 v h) b89 (neg2 b78) b29
  have b68 : ¬ v 68 := u4x0 h.g31.c5080 b29 (neg2 b78) b91
  have b26 : ¬ v 26 := u5x0 (d13421 v h) b64 (neg2 b41) b50 (neg2 b40)
  have b39 : v 39 := u4x1 h.g38.c7036 (neg2 b69) b77 b91
  have b71 : ¬ v 71 := u4x0 (d11617 v h) b68 b61 b5
  have b81 : v 81 := u4x2 h.g39.c7185 b26 b33 b47
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  exact u4x4 h.g34.c6441 b4 b71 (neg2 b81) b46

theorem d13547 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 43 ∨ v 84 ∨ ¬ v 49 ∨ ¬ v 77 ∨ v 54 ∨ v 91 ∨ v 29 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b22 : v 22 := u5x1 h.g30.c5050 (neg2 b67) b29 b84 b91
  have b27 : ¬ v 27 := u3x1 (d13235 v h) (neg2 b22) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b49)
  exact u5x5 h.g13.c2636 (neg2 b77) b28 b54 b27 (neg2 b67)

theorem d13548 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 91 ∨ v 89 ∨ v 29 ∨ v 42 ∨ ¬ v 41 ∨ v 75 ∨ v 40 ∨ v 35 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3309 b35 b55 (neg2 b61)
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b67 : ¬ v 67 := u9x0 (d13547 v h) (neg2 b43) b84 (neg2 b49) (neg2 b77) b54 b91 b29 (neg2 b41)
  have b46 : v 46 := u4x0 h.g24.c4111 b47 b48 b67
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  exact u5x5 h.g35.c6523 (neg2 b50) b4 b75 b39 b89

theorem d13549 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u6x0 (d13546 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b33 : v 33 := u4x1 h.g38.c7110 b5 b40 b47
  have b63 : ¬ v 63 := u6x0 (d13535 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b77 : ¬ v 77 := u11x0 (d13548 v h) b91 b89 b29 b42 (neg2 b41) b75 b40 b35 b48 b47
  have b70 : ¬ v 70 := u4x0 h.g41.c7551 b47 b77 b40
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b85 : ¬ v 85 := u4x3 (d11554 v h) b63 b5 b70
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b50 : ¬ v 50 := u4x1 (d11716 v h) b89 b82 b29
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b78 : ¬ v 78 := u4x2 (d11572 v h) (neg2 b57) b69 b55
  have b76 : v 76 := u5x2 h.g39.c7194 (neg2 b57) b5 b83 b47
  have b68 : v 68 := u4x2 (d11634 v h) (neg2 b57) (neg2 b71) b5
  have b49 : v 49 := u4x3 h.g25.c4275 (neg2 b76) b48 b47
  have b2 : v 2 := u12x2 (d13526 v h) b78 b85 b42 b69 (neg2 b76) b40 (neg2 b33) b5 (neg2 b34) b48 b47
  have b84 : v 84 := u4x2 h.g31.c5077 (neg2 b68) b29 b91
  have b44 : ¬ v 44 := u4x1 h.g1.c116 (neg2 b2) (neg2 b7) (neg2 b49)
  have b30 : ¬ v 30 := u4x1 h.g0.c73 (neg2 b2) (neg2 b6) (neg2 b34)
  have b37 : ¬ v 37 := u4x1 h.g0.c94 (neg2 b2) (neg2 b6) (neg2 b41)
  have b62 : v 62 := u5x3 h.g17.c3304 (neg2 b84) b35 b55 b69
  exact u4x4 h.g32.c5571 (neg2 b62) b37 b30 b44

theorem d13550 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 82 ∨ v 83 ∨ v 29 ∨ v 41 ∨ v 40 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b50 : ¬ v 50 := u4x1 (d11716 v h) b89 b82 b29
  exact u4x4 h.g15.c3036 b29 b50 b57 b35

theorem d13551 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 41 ∨ v 40 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b43 : v 43 := u4x0 h.g23.c4031 b47 b48 (neg2 b70)
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  exact u4x4 h.g21.c3816 (neg2 b77) b42 b40 b41

theorem d13552 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 29 ∨ v 90 ∨ ¬ v 71 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b61 : v 61 := u4x3 (d11734 v h) (neg2 b71) (neg2 b64) b5
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  exact u4x4 h.g48.c8482 (neg2 b61) b35 (neg2 b84) b90

theorem d13553 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 29 ∨ v 55 ∨ v 41 ∨ v 40 ∨ v 35 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u5x0 (d13551 v h) b41 b40 b48 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4464 b48 b47 b49
  have b82 : ¬ v 82 := u5x0 h.g26.c4419 b47 b55 b48 b49
  exact u7x7 (d13550 v h) b70 b82 b83 b29 b41 b40 b35

theorem d13554 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 41 ∨ v 40 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u5x0 (d13551 v h) b41 b40 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b43 : v 43 := u8x0 (d13552 v h) b29 b90 (neg2 b71) b5 b35 b48 b47
  have b49 : v 49 := u8x0 (d13553 v h) b29 b55 b41 b40 b35 b48 b47
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  exact u9x9 (d10991 v h) b40 b35 b76 (neg2 b71) b29 b41 b42 b47 b70

theorem d13555 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 29 ∨ v 90 ∨ v 91 ∨ v 55 ∨ v 41 ∨ ¬ v 71 ∨ v 40 ∨ v 5 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b32 : ¬ v 32 := u3x0 (d13230 v h) (neg2 b39) (neg2 b29)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  exact u5x5 h.g37.c7003 (neg2 b68) b32 b77 b84 b91

theorem d13556 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 42 ∨ ¬ v 29 ∨ v 90 ∨ v 91 ∨ ¬ v 71 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g26.c4464 b48 b47 b49
  have b44 : v 44 := u4x0 h.g23.c4059 b47 b48 b49
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  exact u4x4 h.g32.c5731 (neg2 b68) b30 b37 b91

theorem d13557 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 29 ∨ v 47 ∨ v 90 ∨ v 91 ∨ ¬ v 71 ∨ v 5 ∨ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u10x0 (d13556 v h) (neg2 b42) (neg2 b29) b90 b91 (neg2 b71) b5 b35 b48 b47
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b61 : v 61 := u4x3 (d11734 v h) (neg2 b71) (neg2 b64) b5
  have b84 : v 84 := u4x2 (d11699 v h) (neg2 b64) (neg2 b71) b43
  exact u4x4 h.g48.c8482 (neg2 b61) b35 (neg2 b84) b90

theorem d13558 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b63 : ¬ v 63 := u6x0 (d13535 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b40 : ¬ v 40 := u6x0 (d13546 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b41 : ¬ v 41 := u6x0 (d13549 v h) b5 (neg2 b34) (neg2 b6) b48 b47
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b70 : ¬ v 70 := u5x0 (d13551 v h) b41 b40 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b29 : v 29 := u7x0 (d13554 v h) b41 b40 b5 b35 b48 b47
  have b42 : v 42 := u10x0 (d13555 v h) (neg2 b29) b90 b91 b55 b41 (neg2 b71) b40 b5 b35
  exact u9x9 (d13557 v h) (neg2 b42) (neg2 b29) b47 b90 b91 (neg2 b71) b5 b35 b48

theorem d13559 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 33 ∨ ¬ v 5 ∨ v 35 ∨ ¬ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b26 : v 26 := u4x0 h.g39.c7191 b33 b40 b47
  have b19 : v 19 := u4x0 h.g39.c7164 b33 b40 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b50 : ¬ v 50 := u4x1 (d11686 v h) b75 b89 b82
  have b22 : v 22 := u4x0 h.g12.c2394 b50 b27 b28
  have b15 : v 15 := u4x0 h.g10.c1746 b50 b20 b21
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b19) (neg2 b26)

theorem d13560 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 63 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u5x0 (d13558 v h) (neg2 b34) (neg2 b6) b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b40 : v 40 := u6x0 (d13559 v h) b33 (neg2 b5) b35 (neg2 b6) b47
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b69 : ¬ v 69 := u5x2 (d12381 v h) b41 b54 b48 b42
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b76 : ¬ v 76 := u9x0 (d12360 v h) b47 (neg2 b7) b33 (neg2 b6) (neg2 b5) b35 b48 b42
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b50 : ¬ v 50 := u4x1 (d11686 v h) b75 b89 b82
  have b90 : ¬ v 90 := u7x1 (d12361 v h) b56 b47 b33 (neg2 b6) (neg2 b5) b42
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b62 : ¬ v 62 := u7x5 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b6)
  have b57 : ¬ v 57 := u4x0 (d11637 v h) b76 b83 b90
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b68 : ¬ v 68 := u5x0 h.g41.c7491 b33 b77 b84 b47
  have b64 : ¬ v 64 := u4x1 (d11605 v h) b91 b77 b84
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b32 : ¬ v 32 := u6x0 (d13436 v h) b71 (neg2 b29) b85 (neg2 b6) (neg2 b34)
  have b26 : ¬ v 26 := u3x0 (d13250 v h) (neg2 b22) (neg2 b40)
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  exact u5x5 h.g40.c7293 (neg2 b60) b26 b33 b83 b47

theorem d13561 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 90 ∨ v 70 ∨ ¬ v 29 ∨ ¬ v 40 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b26 : ¬ v 26 := u3x0 (d13250 v h) (neg2 b22) (neg2 b40)
  have b27 : ¬ v 27 := u4x2 h.g2.c320 (neg2 b22) (neg2 b29) (neg2 b34)
  exact u4x4 h.g15.c3004 (neg2 b90) b27 b26 b70

theorem d13562 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 90 ∨ ¬ v 75 ∨ v 61 ∨ v 70 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  have b28 : v 28 := u4x3 h.g13.c2595 (neg2 b75) b26 b61
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d13563 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b5 : v 5 := u5x0 (d13558 v h) (neg2 b34) (neg2 b6) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b40 : v 40 := u6x0 (d13559 v h) b33 (neg2 b5) b35 (neg2 b6) b47
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b69 : ¬ v 69 := u5x2 (d12381 v h) b41 b54 b48 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b75 : v 75 := u7x0 (d13560 v h) b63 (neg2 b29) (neg2 b34) (neg2 b6) b48 b47
  have b68 : v 68 := u4x3 h.g24.c4240 (neg2 b75) b47 b61
  have b84 : v 84 := u5x3 h.g41.c7498 (neg2 b68) b33 (neg2 b75) b91
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b26 : v 26 := u6x0 (d13562 v h) (neg2 b90) (neg2 b75) b61 b70 (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  exact u5x5 h.g14.c2824 (neg2 b84) b28 b55 b27 b69

theorem d13564 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u5x0 (d13558 v h) (neg2 b34) (neg2 b6) b48 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b40 : v 40 := u6x0 (d13559 v h) b33 (neg2 b5) b35 (neg2 b6) b47
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b63 : v 63 := u6x0 (d13563 v h) (neg2 b29) (neg2 b34) (neg2 b6) b48 b47
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g26.c4463 (neg2 b83) b48 b47
  have b77 : v 77 := u6x1 (d12317 v h) (neg2 b69) (neg2 b6) b47 (neg2 b5) b48
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b55 : ¬ v 55 := u5x2 h.g21.c3806 (neg2 b77) b42 b41 (neg2 b69)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b61 : ¬ v 61 := u6x0 (d12323 v h) (neg2 b54) (neg2 b6) (neg2 b5) b35 b42
  have b19 : v 19 := u7x0 (d12396 v h) (neg2 b6) b70 (neg2 b89) (neg2 b7) b61 (neg2 b77)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  exact u4x4 h.g11.c2151 (neg2 b83) b20 b55 b21

theorem d13565 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 70 ∨ v 61 ∨ v 33 ∨ ¬ v 5 ∨ v 35 ∨ ¬ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : v 40 := u6x0 (d13559 v h) b33 (neg2 b5) b35 (neg2 b6) b47
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b54 : v 54 := u4x2 h.g21.c3792 (neg2 b77) b42 b61
  have b83 : v 83 := u7x3 (d11076 v h) b33 (neg2 b77) b35 b42 b47 b70
  have b55 : ¬ v 55 := u4x2 h.g21.c3807 (neg2 b77) b42 b41
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b19 : v 19 := u7x0 (d12396 v h) (neg2 b6) b70 (neg2 b89) (neg2 b7) b61 (neg2 b77)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  exact u4x4 h.g11.c2151 (neg2 b83) b20 b55 b21

theorem d13566 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u5x0 (d13558 v h) (neg2 b34) (neg2 b6) b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b29 : ¬ v 29 := u5x0 (d13564 v h) (neg2 b34) (neg2 b6) b48 b47
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b40 : v 40 := u6x0 (d13559 v h) b33 (neg2 b5) b35 (neg2 b6) b47
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b77 : ¬ v 77 := u8x0 (d13565 v h) b70 b61 b33 (neg2 b5) b35 (neg2 b6) b47
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b90 : v 90 := u4x3 (d11624 v h) b83 (neg2 b57) b29
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b56 : v 56 := u7x0 (d12361 v h) (neg2 b90) b47 b33 (neg2 b6) (neg2 b5) b42
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b68 : v 68 := u4x3 h.g24.c4240 (neg2 b75) b47 b61
  have b84 : v 84 := u5x3 h.g41.c7498 (neg2 b68) b33 (neg2 b75) b91
  have b26 : v 26 := u6x0 (d13562 v h) (neg2 b90) (neg2 b75) b61 b70 (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  exact u5x5 h.g14.c2824 (neg2 b84) b28 b55 b27 b69

theorem d13567 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b5 : v 5 := u5x0 (d13558 v h) (neg2 b34) (neg2 b6) b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b40 : v 40 := u6x0 (d13559 v h) b33 (neg2 b5) b35 (neg2 b6) b47
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b29 : ¬ v 29 := u5x0 (d13564 v h) (neg2 b34) (neg2 b6) b48 b47
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b70 : v 70 := u5x0 (d13566 v h) (neg2 b34) (neg2 b6) b48 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 (d12586 v h) (neg2 b70) b47 b48
  have b90 : v 90 := u4x3 (d11624 v h) b83 (neg2 b57) b29
  exact u7x7 (d12361 v h) b56 (neg2 b90) b47 b33 (neg2 b6) (neg2 b5) b42

theorem d13568 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ v 34 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : v 29 := u4x0 h.g15.c3060 b33 b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b56 : ¬ v 56 := u5x1 (d12879 v h) b34 b33 b48 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b31 : v 31 := u4x0 h.g16.c3114 b33 b34 b35
  have b30 : v 30 := u4x0 h.g15.c3087 b33 b34 b35
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b37 : ¬ v 37 := u3x1 (d13249 v h) (neg2 b30) (neg2 b29)
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b3 : v 3 := u4x0 h.g33.c5794 b71 b38 b85
  have b2 : v 2 := u4x0 h.g31.c5146 b71 b37 b85
  exact u4x4 h.g0.c70 (neg2 b2) (neg2 b30) (neg2 b3) (neg2 b31)

theorem d13569 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 56 ∨ v 83 ∨ v 70 ∨ ¬ v 29 ∨ v 42 ∨ v 35 ∨ v 34 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b50 : ¬ v 50 := u4x1 (d11686 v h) b75 b89 b82
  have b84 : ¬ v 84 := u5x0 h.g17.c3310 b35 b55 b34 b69
  have b68 : ¬ v 68 := u5x1 (d12342 v h) b34 b55 b35 b48
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b64 : ¬ v 64 := u4x1 (d11605 v h) b91 b77 b84
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b5 : v 5 := u4x0 h.g38.c7086 b71 b78 b47
  have b57 : ¬ v 57 := u4x0 (d11637 v h) b76 b83 b90
  have b15 : v 15 := u4x0 h.g10.c1738 b50 b57 b64
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b32 : ¬ v 32 := u6x1 (d13394 v h) b71 (neg2 b29) (neg2 b5) (neg2 b33) b85
  have b81 : v 81 := u9x8 (d9508 v h) b48 b34 (neg2 b15) b69 (neg2 b22) (neg2 b29) b62 b55
  exact u5x5 h.g16.c3229 (neg2 b81) b32 b55 b34 b69

theorem d13570 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 82 ∨ v 56 ∨ v 70 ∨ v 42 ∨ v 35 ∨ v 34 ∨ ¬ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b88 : ¬ v 88 := u5x0 h.g18.c3418 b32 b56 b34 b70
  have b53 : v 53 := u4x1 h.g16.c3123 b32 b34 b35
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b27 : v 27 := u5x1 h.g43.c7779 (neg2 b53) b34 b82 b48
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d13571 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 83 ∨ v 70 ∨ ¬ v 29 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b63 : v 63 := u10x0 (d13569 v h) b56 b83 b70 (neg2 b29) b42 b35 b34 b48 b47
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b32 : v 32 := u9x0 (d13570 v h) b82 b56 b70 b42 b35 b34 (neg2 b6) b48
  have b43 : ¬ v 43 := u6x3 (d12950 v h) (neg2 b32) (neg2 b55) b75 b82 (neg2 b29)
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b5 : ¬ v 5 := u7x3 (d12745 v h) (neg2 b32) b91 (neg2 b33) b77 (neg2 b64) (neg2 b29)
  exact u5x5 h.g40.c7387 (neg2 b64) b5 b77 b40 b91

theorem d13572 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 43 ∨ v 75 ∨ ¬ v 56 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g36.c6687 (neg2 b56) b46 b75 b39

theorem d13573 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 91 ∨ ¬ v 61 ∨ v 75 ∨ ¬ v 69 ∨ ¬ v 56 ∨ v 83 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u5x0 (d13572 v h) (neg2 b43) b75 (neg2 b56) (neg2 b29)
  have b46 : v 46 := u4x3 h.g36.c6834 (neg2 b61) b32 b83
  have b39 : v 39 := u4x1 h.g38.c7054 (neg2 b69) b32 b91
  exact u3x3 (d13260 v h) (neg2 b46) (neg2 b39) (neg2 b43)

theorem d13574 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 61 ∨ v 83 ∨ v 70 ∨ v 42 ∨ v 35 ∨ v 34 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b88 : ¬ v 88 := u4x3 h.g36.c6833 (neg2 b61) b32 b83
  have b53 : v 53 := u4x1 h.g16.c3123 b32 b34 b35
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b27 : v 27 := u4x1 h.g15.c2995 (neg2 b90) (neg2 b53) b70
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d13575 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 70 ∨ ¬ v 29 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b56 : v 56 := u9x0 (d13571 v h) b83 b70 (neg2 b29) b42 b35 (neg2 b6) b48 b47
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b54 : ¬ v 54 := u5x2 h.g18.c3478 (neg2 b90) b34 (neg2 b61) b70
  have b43 : ¬ v 43 := u8x0 (d13573 v h) b91 (neg2 b61) b75 (neg2 b69) (neg2 b56) b83 (neg2 b29)
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b5 : v 5 := u4x1 h.g6.c839 (neg2 b82) b62 (neg2 b64)
  have b32 : v 32 := u8x0 (d13574 v h) (neg2 b61) b83 b70 b42 b35 b34 (neg2 b6)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b74 : ¬ v 74 := u4x2 h.g38.c7045 (neg2 b69) b39 b91
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b28 : v 28 := u4x1 h.g13.c2634 (neg2 b77) b54 (neg2 b60)
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d13576 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 29 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b83 : v 83 := u8x0 (d13575 v h) b70 (neg2 b29) b42 b35 (neg2 b6) b48 b47
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b56 : ¬ v 56 := u4x0 h.g44.c7863 b48 b34 (neg2 b83)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  exact u5x5 (d9045 v h) b42 b35 b90 (neg2 b77) (neg2 b55)

theorem d13577 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b70 : v 70 := u7x0 (d13576 v h) (neg2 b29) b42 b35 (neg2 b6) b48 b47
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b55 : ¬ v 55 := u5x3 (d12766 v h) b47 b40 (neg2 b70) b42
  exact u4x4 h.g17.c3312 (neg2 b84) b35 b55 b34

theorem d13578 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 29 ∨ v 35 ∨ v 34 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b43 : v 43 := u4x0 h.g23.c4031 b47 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 (d12586 v h) (neg2 b70) b47 b48
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b85 : ¬ v 85 := u5x0 h.g17.c3339 b29 b56 b34 b35
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b32 : v 32 := u4x1 h.g35.c6460 b4 b39 b85
  have b31 : v 31 := u4x1 h.g33.c5812 b3 b38 b85
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d13579 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 73 ∨ v 38 ∨ ¬ v 46 ∨ ¬ v 89 ∨ v 69 ∨ ¬ v 32 ∨ v 77 ∨ ¬ v 33 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b45 : ¬ v 45 := u4x1 h.g3.c411 (neg2 b31) (neg2 b32) (neg2 b46)
  have b80 : ¬ v 80 := u5x0 h.g25.c4381 b45 b47 b48 b69
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b19 : v 19 := u4x0 h.g38.c7139 b73 b80 (neg2 b89)
  have b17 : v 17 := u5x1 h.g34.c6309 (neg2 b66) b77 b38 b45
  exact u4x4 h.g2.c265 (neg2 b17) (neg2 b31) (neg2 b19) (neg2 b33)

theorem d13580 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 46 ∨ v 69 ∨ ¬ v 32 ∨ v 56 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b73 : ¬ v 73 := u5x0 h.g20.c3684 b38 b54 b61 b42
  have b31 : ¬ v 31 := u11x0 (d13579 v h) b73 b38 (neg2 b46) (neg2 b89) b69 (neg2 b32) b77 (neg2 b33) b48 b47
  have b68 : ¬ v 68 := u5x0 h.g34.c6361 b31 b77 b38 b91
  have b87 : ¬ v 87 := u5x0 h.g18.c3393 b31 b56 b34 b35
  have b52 : v 52 := u4x1 h.g15.c3096 b31 b34 b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b21 : v 21 := u4x0 h.g46.c8134 b35 b42 b87
  have b20 : v 20 := u5x1 h.g43.c7734 (neg2 b52) b75 b82 b48
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d13581 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 39 ∨ ¬ v 43 ∨ ¬ v 32 ∨ v 56 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : ¬ v 69 := u4x0 h.g38.c7036 b39 b77 b91
  have b85 : ¬ v 85 := u5x0 h.g17.c3339 b29 b56 b34 b35
  have b38 : v 38 := u10x0 (d13580 v h) (neg2 b46) b69 (neg2 b32) b56 b42 b35 (neg2 b6) b48 b47
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  have b49 : v 49 := u4x3 h.g23.c4086 b45 b47 b48
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b18 : v 18 := u5x1 h.g37.c6955 (neg2 b66) b77 b39 b91
  have b71 : v 71 := u4x1 h.g34.c6442 b4 b39 b85
  have b15 : ¬ v 15 := u4x0 h.g2.c297 (neg2 b43) (neg2 b18) (neg2 b46)
  exact u5x5 h.g10.c1820 (neg2 b71) b15 b54 b61 (neg2 b66)

theorem d13582 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 43 ∨ ¬ v 32 ∨ v 56 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b74 : ¬ v 74 := u5x0 h.g20.c3711 b39 b54 b61 b42
  have b69 : ¬ v 69 := u4x0 h.g38.c7036 b39 b77 b91
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b46 : ¬ v 46 := u10x0 (d13581 v h) b39 (neg2 b43) (neg2 b32) b56 b42 b35 (neg2 b6) b48 b47
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b81 : ¬ v 81 := u5x0 h.g26.c4408 b46 b47 b48 b69
  have b25 : v 25 := u5x1 h.g37.c6982 (neg2 b67) b77 b39 b91
  have b26 : v 26 := u4x0 h.g39.c7166 b74 b81 (neg2 b89)
  exact u4x4 h.g2.c331 (neg2 b25) (neg2 b32) (neg2 b26) (neg2 b33)

theorem d13583 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 32 ∨ v 56 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b39 : v 39 := u9x0 (d13582 v h) (neg2 b43) (neg2 b32) b56 b42 b35 (neg2 b6) b48 b47
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b41 : v 41 := u7x4 (d13550 v h) b70 b82 b83 b29 b40 b35
  have b4 : v 4 := u5x1 h.g35.c6519 (neg2 b50) b75 b82 b46
  exact u4x4 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6) (neg2 b41)

theorem d13584 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 56 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b43 : ¬ v 43 := u8x0 (d13583 v h) (neg2 b32) b56 b42 b35 (neg2 b6) b48 b47
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b82 : v 82 := u4x2 (d11540 v h) b29 (neg2 b50) b43
  have b5 : v 5 := u5x1 h.g40.c7384 (neg2 b64) b77 (neg2 b82) b91
  have b40 : ¬ v 40 := u7x5 (d11162 v h) (neg2 b32) b91 (neg2 b33) (neg2 b64) b77 (neg2 b5)
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  exact u5x5 h.g41.c7521 (neg2 b69) b40 b77 (neg2 b82) b47

theorem d13585 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b32 : ¬ v 32 := u7x0 (d13584 v h) b56 b42 b35 (neg2 b6) b48 b47
  have b88 : ¬ v 88 := u5x0 h.g18.c3418 b32 b56 b34 b70
  have b82 : v 82 := u9x1 (d13570 v h) b32 b56 b70 b42 b35 b34 (neg2 b6) b48
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b5 : ¬ v 5 := u6x4 (d12317 v h) (neg2 b69) b77 (neg2 b6) b47 b48
  have b81 : v 81 := u4x2 h.g43.c7671 b27 b34 b48
  have b71 : v 71 := u4x1 h.g38.c7089 b5 (neg2 b82) b47
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  exact u5x5 h.g37.c7006 (neg2 b68) b32 b77 (neg2 b81) b91

theorem d13586 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b56 : v 56 := u6x0 (d13585 v h) b42 b35 (neg2 b6) b48 b47
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b5 : ¬ v 5 := u6x4 (d12317 v h) (neg2 b69) b77 (neg2 b6) b47 b48
  have b75 : ¬ v 75 := u4x1 h.g38.c7098 b5 (neg2 b82) b47
  have b71 : v 71 := u4x1 h.g38.c7089 b5 (neg2 b82) b47
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  have b64 : ¬ v 64 := u5x0 h.g40.c7386 b5 b77 (neg2 b82) b47
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b91 : ¬ v 91 := u5x4 h.g47.c8321 (neg2 b55) b42 b35 (neg2 b84)
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b38 : v 38 := u4x1 h.g34.c6388 (neg2 b69) b77 b91
  have b63 : v 63 := u5x3 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b70
  have b31 : ¬ v 31 := u4x0 h.g3.c391 (neg2 b38) (neg2 b33) (neg2 b40)
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  exact u4x4 h.g34.c6240 (neg2 b63) b45 b31 b83

theorem d13587 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 32 ∨ v 91 ∨ ¬ v 69 ∨ ¬ v 33 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b39 : v 39 := u4x1 h.g38.c7036 (neg2 b69) b77 b91
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33) (neg2 b40)

theorem d13588 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b56 : v 56 := u6x0 (d13585 v h) b42 b35 (neg2 b6) b48 b47
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b61 : v 61 := u6x0 (d13586 v h) b42 b35 (neg2 b6) b48 b47
  have b91 : ¬ v 91 := u4x3 h.g48.c8486 (neg2 b61) b35 b42
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b32 : v 32 := u8x0 (d13574 v h) (neg2 b61) b83 b70 b42 b35 b34 (neg2 b6)
  have b77 : v 77 := u6x0 (d13587 v h) (neg2 b32) b91 (neg2 b69) (neg2 b33) b47
  have b62 : ¬ v 62 := u5x3 h.g21.c3794 (neg2 b77) b42 b54 (neg2 b69)
  have b49 : v 49 := u4x1 h.g48.c8352 (neg2 b56) b35 b42
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b39 : ¬ v 39 := u4x1 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b40)
  have b75 : ¬ v 75 := u4x1 h.g38.c7098 b5 (neg2 b82) b47
  have b71 : v 71 := u4x1 h.g38.c7089 b5 (neg2 b82) b47
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b74 : ¬ v 74 := u4x2 h.g38.c7045 (neg2 b69) b39 b91
  have b46 : v 46 := u4x1 h.g36.c6687 (neg2 b56) b75 b39
  have b26 : v 26 := u4x0 h.g39.c7170 b74 (neg2 b82) b47
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b22 : ¬ v 22 := u3x1 (d13250 v h) (neg2 b26) (neg2 b40)
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b89 : v 89 := u5x4 h.g35.c6523 (neg2 b50) b4 b75 b39
  have b28 : v 28 := u4x1 h.g13.c2637 (neg2 b77) b54 b27
  have b68 : v 68 := u5x4 h.g12.c2473 (neg2 b71) b22 b54 b27
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  have b19 : v 19 := u6x0 (d13531 v h) b64 b57 (neg2 b89) (neg2 b41) b70
  have b21 : v 21 := u9x0 (d11064 v h) b54 (neg2 b77) (neg2 b33) (neg2 b55) b35 b83 (neg2 b40) b42
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21) (neg2 b28)

theorem d13589 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 89 ∨ v 40 ∨ v 62 ∨ ¬ v 77 ∨ ¬ v 43 ∨ v 91 ∨ ¬ v 69 ∨ ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 82 ∨ v 70 ∨ v 54 ∨ ¬ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b74 : ¬ v 74 := u4x2 h.g38.c7045 (neg2 b69) b39 b91
  have b60 : v 60 := u4x2 h.g20.c3620 b39 b40 (neg2 b69)
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b28 : v 28 := u4x1 h.g13.c2634 (neg2 b77) b54 (neg2 b60)
  have b5 : ¬ v 5 := u4x0 h.g0.c62 (neg2 b26) (neg2 b7) (neg2 b28)
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b19 : v 19 := u6x0 (d13531 v h) b64 b57 (neg2 b89) (neg2 b41) b70
  have b21 : ¬ v 21 := u4x2 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  have b14 : v 14 := u6x0 (d12442 v h) b21 (neg2 b77) (neg2 b82) b54 b62
  have b8 : ¬ v 8 := u4x0 h.g1.c216 (neg2 b43) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  have b12 : ¬ v 12 := u4x0 h.g1.c167 (neg2 b26) (neg2 b14) (neg2 b28)
  exact u4x4 h.g8.c1114 b8 b12 b13 b64

theorem d13590 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 31 ∨ v 66 ∨ v 52 ∨ ¬ v 90 ∨ v 70 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : v 12 := u4x2 h.g10.c1708 (neg2 b90) b13 b70
  have b10 : v 10 := u4x0 h.g8.c1123 b52 b13 b66
  exact u4x4 h.g1.c181 (neg2 b10) (neg2 b31) (neg2 b12) (neg2 b33)

theorem d13591 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b29 : ¬ v 29 := u6x0 (d13577 v h) b42 b35 (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d13578 v h) b29 b35 b34 b48 b47
  have b56 : v 56 := u6x0 (d13585 v h) b42 b35 (neg2 b6) b48 b47
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b49 : v 49 := u4x1 h.g48.c8352 (neg2 b56) b35 b42
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b61 : v 61 := u6x0 (d13586 v h) b42 b35 (neg2 b6) b48 b47
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b91 : ¬ v 91 := u4x3 h.g48.c8486 (neg2 b61) b35 b42
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b32 : v 32 := u8x0 (d13574 v h) (neg2 b61) b83 b70 b42 b35 b34 (neg2 b6)
  have b77 : v 77 := u6x0 (d13587 v h) (neg2 b32) b91 (neg2 b69) (neg2 b33) b47
  have b62 : ¬ v 62 := u5x3 h.g21.c3794 (neg2 b77) b42 b54 (neg2 b69)
  have b40 : ¬ v 40 := u6x0 (d13588 v h) b42 b35 (neg2 b6) b48 b47
  have b75 : ¬ v 75 := u5x2 h.g41.c7528 (neg2 b69) b40 (neg2 b82) b91
  have b89 : v 89 := u11x2 (d13548 v h) (neg2 b77) b91 b29 b42 (neg2 b41) b75 b40 b35 b48 b47
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b78 : ¬ v 78 := u4x2 h.g31.c5080 (neg2 b68) b29 b91
  have b39 : v 39 := u15x0 (d13589 v h) (neg2 b89) b40 b62 (neg2 b77) (neg2 b43) b91 (neg2 b69) (neg2 b49) (neg2 b41) (neg2 b82) b70 b54 (neg2 b6) b47
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b81 : ¬ v 81 := u5x3 h.g35.c6522 (neg2 b50) b4 b75 b46
  have b71 : v 71 := u4x1 h.g34.c6438 b4 b78 b46
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u3x0 (d13235 v h) (neg2 b27) (neg2 b41)
  have b5 : ¬ v 5 := u4x0 h.g0.c61 (neg2 b26) (neg2 b6) (neg2 b27)
  have b88 : v 88 := u4x3 h.g46.c8161 b28 b35 b42
  have b60 : ¬ v 60 := u5x3 h.g12.c2472 (neg2 b71) b22 b54 b28
  have b53 : ¬ v 53 := u4x2 h.g14.c2829 (neg2 b84) b28 b62
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b19 : v 19 := u6x0 (d13531 v h) b64 b57 (neg2 b89) (neg2 b41) b70
  have b18 : ¬ v 18 := u4x0 h.g2.c268 (neg2 b32) (neg2 b19) (neg2 b33)
  have b20 : ¬ v 20 := u4x2 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  have b52 : ¬ v 52 := u5x2 h.g12.c2293 (neg2 b88) b18 b20 b70
  have b66 : ¬ v 66 := u4x3 h.g10.c1793 b18 b53 b60
  have b31 : v 31 := u4x0 h.g15.c3096 b52 b34 b35
  have b13 : v 13 := u7x0 (d13590 v h) (neg2 b31) b66 b52 (neg2 b90) b70 (neg2 b33)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b12 : ¬ v 12 := u4x0 h.g1.c166 (neg2 b26) (neg2 b13) (neg2 b27)
  exact u4x4 h.g9.c1542 (neg2 b84) b14 b12 b62

theorem d13592 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b42 : v 42 := u5x0 (d13591 v h) b35 (neg2 b6) b48 b47
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b70 : ¬ v 70 := u4x0 h.g45.c8055 b48 b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b13 : v 13 := u4x0 h.g42.c7623 b34 b41 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b84 : ¬ v 84 := u5x0 h.g17.c3310 b35 b55 b34 b69
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b61 : ¬ v 61 := u5x0 h.g48.c8461 b35 b76 b83 b90
  have b77 : ¬ v 77 := u5x0 h.g13.c2629 b28 b54 b61 b68
  have b64 : ¬ v 64 := u4x1 (d11605 v h) b91 b77 b84
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b44 : v 44 := u4x0 h.g23.c4059 b47 b48 b49
  have b46 : v 46 := u4x0 h.g24.c4113 b47 b48 b49
  have b81 : v 81 := u4x2 h.g46.c8157 b28 b35 b49
  have b79 : v 79 := u4x2 h.g46.c8103 b14 b35 b49
  have b32 : v 32 := u5x1 h.g16.c3231 (neg2 b81) b55 b34 b35
  have b30 : v 30 := u5x1 h.g16.c3177 (neg2 b79) b55 b34 b35
  exact u4x4 h.g3.c407 (neg2 b30) (neg2 b44) (neg2 b32) (neg2 b46)

theorem d13593 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b70 : ¬ v 70 := u4x0 h.g45.c8055 b48 b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b78 : ¬ v 78 := u5x0 h.g16.c3148 b29 b55 b34 b69
  have b61 : ¬ v 61 := u5x0 h.g29.c4870 b29 b76 b83 b90
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b5 : ¬ v 5 := u10x8 (d10709 v h) (neg2 b35) (neg2 b7) b34 b63 b71 b41 b85 (neg2 b42) b70
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d13594 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 69 ∨ v 90 ∨ v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b13 : v 13 := u4x0 h.g42.c7623 b34 b41 b48
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b62 : ¬ v 62 := u7x5 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b6)
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  have b5 : v 5 := u4x0 h.g38.c7086 b71 b78 b47
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b2 : v 2 := u4x0 h.g31.c5140 b71 b78 b85
  have b79 : v 79 := u4x2 h.g38.c7131 b12 b33 b47
  have b9 : v 9 := u5x1 h.g9.c1405 (neg2 b79) b12 b62 b69
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b6) (neg2 b13)

theorem d13595 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ v 71 ∨ ¬ v 41 ∨ v 69 ∨ v 70 ∨ ¬ v 35 ∨ v 34 ∨ ¬ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u4x0 h.g38.c7086 b71 b78 b47
  have b4 : v 4 := u4x0 h.g34.c6436 b71 b78 b85
  have b3 : v 3 := u4x0 h.g32.c5788 b71 b78 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b31 : ¬ v 31 := u4x1 h.g0.c78 (neg2 b3) (neg2 b7) (neg2 b35)
  have b26 : v 26 := u4x0 h.g39.c7191 b33 b40 b47
  have b88 : ¬ v 88 := u5x0 h.g18.c3436 b32 b33 b34 b70
  have b81 : ¬ v 81 := u5x0 h.g16.c3247 b32 b33 b34 b69
  have b24 : v 24 := u4x0 h.g33.c5860 b31 b81 b88
  exact u4x4 h.g0.c55 (neg2 b3) (neg2 b24) (neg2 b5) (neg2 b26)

theorem d13596 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 90 ∨ v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u8x0 (d13594 v h) b69 b90 b61 b70 (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b78 : v 78 := u10x0 (d13595 v h) b85 b71 (neg2 b41) b69 b70 (neg2 b35) b34 (neg2 b6) b47
  have b5 : v 5 := u4x3 (d11576 v h) b62 (neg2 b78) b69
  have b55 : v 55 := u4x1 (d11570 v h) b62 b69 (neg2 b78)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u6x6 (d12758 v h) b33 b40 b70 (neg2 b55) b34 b42

theorem d13599 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 5 ∨ ¬ v 68 ∨ v 77 ∨ v 69 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b49 : v 49 := u4x1 h.g26.c4491 (neg2 b84) b47 b48
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b43 : v 43 := u5x1 h.g25.c4327 (neg2 b78) b47 b48 b69
  have b62 : v 62 := u4x0 (d11576 v h) (neg2 b78) b69 b5
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b91 : ¬ v 91 := u5x0 h.g22.c3982 b42 b56 (neg2 b62) b70
  exact u5x5 h.g30.c5062 (neg2 b68) b29 b77 (neg2 b78) b91

theorem d13601 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 68 ∨ v 69 ∨ v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b49 : v 49 := u4x1 h.g26.c4491 (neg2 b84) b47 b48
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b78 : ¬ v 78 := u9x0 (d13599 v h) b5 (neg2 b68) b77 b69 b70 (neg2 b6) b48 b47
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b64 : ¬ v 64 := u4x1 (d11610 v h) (neg2 b71) b54 b61
  have b29 : ¬ v 29 := u6x1 (d12078 v h) b48 b64 b47 (neg2 b84) (neg2 b35)
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b46 : ¬ v 46 := u6x0 (d12518 v h) (neg2 b7) b85 (neg2 b49) b78 (neg2 b35)
  have b63 : v 63 := u5x3 h.g8.c1009 (neg2 b89) b5 b56 b70
  have b32 : v 32 := u4x2 h.g37.c6888 (neg2 b63) b46 b83
  have b4 : v 4 := u5x1 h.g35.c6519 (neg2 b50) b75 b82 b46
  exact u4x4 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7) (neg2 b35)

theorem d13602 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 90 ∨ v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b41 : v 41 := u8x0 (d13594 v h) b69 b90 b61 b70 (neg2 b6) b48 b47
  have b68 : v 68 := u8x0 (d13596 v h) b69 b90 b61 b70 (neg2 b6) b48 b47
  have b5 : v 5 := u8x0 (d13601 v h) (neg2 b68) b69 b61 b70 (neg2 b6) b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u4x4 h.g41.c7515 (neg2 b68) b33 b40 b47

theorem d13603 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 69 ∨ ¬ v 35 ∨ ¬ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u4x4 h.g41.c7542 (neg2 b69) b40 b33 b47

theorem d13604 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 77 ∨ ¬ v 78 ∨ v 33 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b29 : v 29 := u4x0 h.g15.c3059 b33 b34 (neg2 b68)
  have b49 : v 49 := u4x1 h.g26.c4491 (neg2 b84) b47 b48
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u6x2 (d12078 v h) b48 (neg2 b29) b47 (neg2 b84) (neg2 b35)
  exact u4x4 (d11592 v h) (neg2 b64) b77 b43 (neg2 b78)

theorem d13605 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 90 ∨ v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b69 : v 69 := u7x0 (d13602 v h) b90 b61 b70 (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b5 : ¬ v 5 := u6x0 (d13603 v h) (neg2 b41) (neg2 b69) (neg2 b35) (neg2 b6) b47
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7107 b5 b33 b47
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b40 : v 40 := u4x2 h.g38.c7110 b5 b33 b47
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b68 : ¬ v 68 := u7x0 (d13604 v h) b77 (neg2 b78) b33 (neg2 b6) b48 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b50 : ¬ v 50 := u4x1 (d11686 v h) b75 b89 b82
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b57 : ¬ v 57 := u4x1 (d11641 v h) b76 (neg2 b78) b90
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b8 : v 8 := u4x0 h.g8.c1090 b50 b57 b64
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b12 : ¬ v 12 := u3x1 (d13252 v h) (neg2 b8) (neg2 b40)
  have b79 : ¬ v 79 := u6x0 (d9532 v h) (neg2 b8) b62 (neg2 b22) b55 (neg2 b29)
  exact u4x4 h.g38.c7131 b12 b33 b79 b47

theorem d13606 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 90 ∨ v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u7x0 (d13605 v h) b90 b61 b70 (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b69 : v 69 := u7x0 (d13602 v h) b90 b61 b70 (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b5 : ¬ v 5 := u6x0 (d13603 v h) (neg2 b41) (neg2 b69) (neg2 b35) (neg2 b6) b47
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b71 : ¬ v 71 := u4x0 (d11617 v h) b68 b61 b5
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b40 : v 40 := u4x2 h.g38.c7092 b5 b71 b47
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b64 : ¬ v 64 := u4x0 (d11737 v h) b62 b5 (neg2 b78)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b57 : ¬ v 57 := u4x1 (d11641 v h) b76 (neg2 b78) b90
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b63 : v 63 := u5x3 h.g8.c1009 (neg2 b89) b5 b56 b70
  have b19 : v 19 := u6x0 (d13531 v h) b64 b57 (neg2 b89) (neg2 b41) b70
  have b83 : v 83 := u4x3 h.g40.c7356 (neg2 b63) b47 b76
  have b20 : ¬ v 20 := u4x2 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b41)
  exact u4x4 h.g42.c7647 b20 b34 (neg2 b83) b48

theorem d13607 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ v 83 ∨ ¬ v 84 ∨ ¬ v 68 ∨ v 5 ∨ v 90 ∨ v 70 ∨ v 42 ∨ v 34 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b89 : v 89 := u5x3 (d10419 v h) (neg2 b78) (neg2 b68) b90 b29
  have b91 : v 91 := u4x3 h.g31.c5080 (neg2 b68) b29 (neg2 b78)
  have b55 : v 55 := u5x2 h.g16.c3149 (neg2 b78) b29 b34 (neg2 b68)
  have b63 : v 63 := u5x3 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b70
  have b75 : v 75 := u5x2 h.g47.c8303 (neg2 b55) b42 (neg2 b84) (neg2 b91)
  exact u4x4 h.g40.c7365 (neg2 b63) b47 (neg2 b75) b83

theorem d13608 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 69 ∨ v 61 ∨ v 42 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  exact u4x4 h.g41.c7524 (neg2 b69) b40 b77 b47

theorem d13609 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 64 ∨ v 54 ∨ ¬ v 50 ∨ v 57 ∨ ¬ v 40 ∨ v 83 ∨ ¬ v 33 ∨ v 5 ∨ ¬ v 41 ∨ v 70 ∨ ¬ v 35 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b63 : v 63 := u5x3 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b70
  have b19 : v 19 := u6x0 (d13531 v h) b64 b57 (neg2 b89) (neg2 b41) b70
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b21 : ¬ v 21 := u4x2 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b35)
  have b20 : ¬ v 20 := u4x2 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b41)
  exact u4x4 h.g11.c1962 (neg2 b76) b20 b54 b21

theorem d13610 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 55 ∨ v 89 ∨ v 75 ∨ ¬ v 50 ∨ ¬ v 68 ∨ ¬ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b31 : v 31 := u5x1 h.g16.c3203 (neg2 b80) b55 b34 (neg2 b68)
  have b3 : v 3 := u5x1 h.g33.c5872 (neg2 b50) b75 (neg2 b80) b89
  exact u4x4 h.g0.c78 (neg2 b3) (neg2 b31) (neg2 b7) (neg2 b35)

theorem d13611 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b69 : v 69 := u7x0 (d13602 v h) b90 b61 b70 (neg2 b6) b48 b47
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b5 : ¬ v 5 := u6x0 (d13603 v h) (neg2 b41) (neg2 b69) (neg2 b35) (neg2 b6) b47
  have b33 : v 33 := u7x0 (d13605 v h) b90 b61 b70 (neg2 b6) b48 b47
  have b68 : v 68 := u7x0 (d13606 v h) b90 b61 b70 (neg2 b6) b48 b47
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b40 : v 40 := u5x0 (d13608 v h) (neg2 b69) b61 b42 b47
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b54 : ¬ v 54 := u4x1 h.g15.c3050 b29 b34 (neg2 b68)
  have b78 : ¬ v 78 := u11x1 (d13607 v h) b29 b83 (neg2 b84) (neg2 b68) b5 b90 b70 b42 b34 b47
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b64 : ¬ v 64 := u4x1 (d11610 v h) (neg2 b71) b54 b61
  have b89 : ¬ v 89 := u13x0 (d13609 v h) b64 b54 (neg2 b50) b57 (neg2 b40) b83 (neg2 b33) b5 (neg2 b41) b70 (neg2 b35) b47
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b80 : ¬ v 80 := u8x0 (d13610 v h) b55 b89 b75 (neg2 b50) (neg2 b68) (neg2 b35) b34
  have b20 : v 20 := u4x0 h.g42.c7644 b34 b80 b48
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b15 : ¬ v 15 := u3x0 (d13241 v h) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  exact u5x5 h.g10.c1839 (neg2 b71) b15 b19 b61 b21

theorem d13612 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 40 ∨ ¬ v 71 ∨ ¬ v 41 ∨ v 61 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b15 : ¬ v 15 := u3x0 (d13241 v h) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  exact u5x5 h.g10.c1839 (neg2 b71) b15 b19 b61 b21

theorem d13613 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b90 : v 90 := u6x0 (d13611 v h) b61 b70 (neg2 b6) b48 b47
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b49 : v 49 := u4x3 h.g26.c4437 (neg2 b82) b47 b48
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b75 : ¬ v 75 := u4x1 h.g38.c7098 b5 (neg2 b82) b47
  have b71 : v 71 := u4x1 h.g38.c7089 b5 (neg2 b82) b47
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b68 : v 68 := u4x1 (d11612 v h) (neg2 b71) b61 b54
  have b20 : ¬ v 20 := u6x0 (d13612 v h) (neg2 b40) (neg2 b71) (neg2 b41) b61 (neg2 b6)
  have b80 : v 80 := u4x2 h.g42.c7644 b20 b34 b48
  have b52 : ¬ v 52 := u4x2 h.g12.c2347 (neg2 b90) b20 b70
  have b45 : v 45 := u4x1 h.g33.c6036 (neg2 b56) b75 (neg2 b80)
  have b31 : v 31 := u4x0 h.g15.c3095 b52 b34 (neg2 b68)
  exact u4x4 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b35) (neg2 b49)

theorem d13614 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 5 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b83 : ¬ v 83 := u4x2 h.g42.c7647 b20 b34 b48
  have b33 : v 33 := u4x1 h.g40.c7320 (neg2 b61) b83 b47
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b19 : v 19 := u4x2 h.g12.c2356 (neg2 b90) b20 b70
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b21 : ¬ v 21 := u4x2 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b35)
  have b15 : ¬ v 15 := u3x0 (d13240 v h) (neg2 b19) (neg2 b40)
  have b71 : v 71 := u4x1 h.g38.c7089 b5 (neg2 b82) b47
  exact u5x5 h.g10.c1827 (neg2 b71) b15 b54 b20 b21

theorem d13615 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 89 ∨ ¬ v 57 ∨ v 59 ∨ v 19 ∨ v 21 ∨ v 5 ∨ ¬ v 40 ∨ ¬ v 61 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b68 : v 68 := u4x2 (d11634 v h) (neg2 b57) (neg2 b71) b5
  have b64 : ¬ v 64 := u4x0 (d11653 v h) (neg2 b57) b5 (neg2 b71)
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b29 : ¬ v 29 := u6x1 (d12078 v h) b48 b64 b47 (neg2 b84) (neg2 b35)
  have b62 : v 62 := u4x3 h.g11.c2190 (neg2 b84) b21 b19
  have b33 : v 33 := u4x1 h.g40.c7320 (neg2 b61) b83 b47
  have b75 : ¬ v 75 := u5x2 h.g39.c7203 (neg2 b57) b5 b83 b47
  have b54 : ¬ v 54 := u4x1 h.g15.c3047 b29 (neg2 b61) (neg2 b68)
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b77 : ¬ v 77 := u4x0 h.g21.c3795 b42 b54 (neg2 b62)
  have b82 : v 82 := u4x3 (d11686 v h) b75 (neg2 b50) b89
  have b52 : ¬ v 52 := u5x0 h.g47.c8224 b21 b75 b42 b89
  have b66 : ¬ v 66 := u5x0 h.g41.c7440 b19 b77 (neg2 b82) b47
  have b31 : v 31 := u4x0 h.g15.c3088 b52 b59 b66
  have b38 : v 38 := u4x0 h.g19.c3576 b52 b59 b42
  exact u4x4 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b33) (neg2 b40)

theorem d13616 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 5 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b20 : v 20 := u7x0 (d13614 v h) b5 (neg2 b40) b70 (neg2 b6) b48 b47
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b15 : ¬ v 15 := u3x0 (d13241 v h) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  have b59 : ¬ v 59 := u4x2 h.g10.c1761 b15 b19 b21
  have b57 : v 57 := u4x2 h.g10.c1758 b15 b19 b21
  have b89 : ¬ v 89 := u4x0 h.g8.c1030 b5 (neg2 b57) b70
  have b71 : ¬ v 71 := u12x0 (d13615 v h) b89 (neg2 b57) b59 b19 b21 b5 (neg2 b40) (neg2 b61) (neg2 b6) b48 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b29 : v 29 := u6x3 (d10498 v h) (neg2 b57) b34 (neg2 b78) b5 b70
  have b64 : ¬ v 64 := u4x0 (d11740 v h) (neg2 b57) (neg2 b78) b5
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  exact u7x7 (d12733 v h) b90 (neg2 b61) (neg2 b29) (neg2 b43) b47 b48 b42

theorem d13617 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b33 : v 33 := u5x3 (d10977 v h) b34 (neg2 b61) b69 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  exact u5x5 h.g29.c4870 (neg2 b61) b29 b76 b83 b90

theorem d13618 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 70 ∨ v 47 ∨ ¬ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u6x0 (d13617 v h) (neg2 b40) b70 (neg2 b6) b48 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  exact u7x7 (d13616 v h) (neg2 b41) b5 (neg2 b40) b70 (neg2 b6) b48 b47

theorem d13619 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 29 ∨ ¬ v 41 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b40 : ¬ v 40 := u5x0 (d13618 v h) b70 b47 (neg2 b6) b48
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b49 : v 49 := u4x3 h.g26.c4464 (neg2 b83) b48 b47
  have b20 : v 20 := u4x0 h.g42.c7647 b34 (neg2 b83) b48
  have b27 : v 27 := u4x0 h.g43.c7674 b34 (neg2 b83) b48
  have b68 : ¬ v 68 := u4x0 h.g45.c7998 b34 (neg2 b83) b48
  have b57 : ¬ v 57 := u5x0 (d10391 v h) b68 b78 b5 b70
  have b46 : ¬ v 46 := u6x0 (d12518 v h) (neg2 b7) b85 (neg2 b49) b78 (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b15 : ¬ v 15 := u3x0 (d13241 v h) (neg2 b20) (neg2 b41)
  have b22 : ¬ v 22 := u3x0 (d13235 v h) (neg2 b27) (neg2 b41)
  have b19 : v 19 := u4x1 h.g10.c1758 b15 b57 b21
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b26 : v 26 := u4x1 h.g12.c2405 b22 b57 (neg2 b67)
  exact u4x4 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20) (neg2 b27)

theorem d13620 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 64 ∨ ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b8 : ¬ v 8 := u4x0 h.g1.c216 (neg2 b43) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  have b12 : ¬ v 12 := u4x0 h.g1.c188 (neg2 b33) (neg2 b14) (neg2 b35)
  exact u4x4 h.g8.c1114 b8 b12 b13 b64

theorem d13621 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 41 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u5x0 (d13618 v h) b70 b47 (neg2 b6) b48
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b56 : v 56 := u7x0 (d13619 v h) b29 (neg2 b41) b70 (neg2 b6) b48 b47
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b49 : v 49 := u4x1 h.g47.c8334 (neg2 b56) b75 b42
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b62 : ¬ v 62 := u5x3 h.g21.c3794 (neg2 b77) b42 b54 (neg2 b69)
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b14 : ¬ v 14 := u7x0 (d13620 v h) b64 (neg2 b43) (neg2 b49) (neg2 b33) (neg2 b35) (neg2 b6)
  have b21 : v 21 := u6x1 (d12442 v h) b14 (neg2 b77) (neg2 b82) b54 b62
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g2.c272 (neg2 b33) (neg2 b21) (neg2 b35)
  exact u4x4 h.g12.c2356 (neg2 b90) b20 b19 b70

theorem d13622 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 29 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u5x0 (d13618 v h) b70 b47 (neg2 b6) b48
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b49 : v 49 := u4x1 h.g47.c8334 (neg2 b56) b75 b42
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  exact u4x4 h.g23.c4030 b43 b47 b48 b64

theorem d13623 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u5x0 (d13618 v h) b70 b47 (neg2 b6) b48
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b56 : ¬ v 56 := u6x0 (d13622 v h) (neg2 b29) b70 (neg2 b6) b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b43 : ¬ v 43 := u7x3 (d12733 v h) b90 (neg2 b61) (neg2 b29) b47 b48 b42
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b49 : v 49 := u4x3 h.g23.c4032 b43 b47 b48
  have b68 : v 68 := u5x4 h.g24.c4138 (neg2 b71) b43 b47 b48
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b32 : v 32 := u4x1 h.g36.c6832 (neg2 b61) b83 b90
  have b31 : v 31 := u4x1 h.g34.c6184 (neg2 b61) b83 b90
  have b63 : ¬ v 63 := u4x0 h.g30.c4935 b43 (neg2 b71) b83
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b88 : ¬ v 88 := u5x0 h.g8.c1001 b4 b5 b63 (neg2 b64)
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b24 : v 24 := u4x0 h.g33.c5848 b74 b38 b88
  have b22 : v 22 := u5x1 h.g29.c4852 (neg2 b60) (neg2 b71) b83 b90
  exact u4x4 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24) (neg2 b31)

theorem d13624 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b61 : v 61 := u5x0 (d13613 v h) b70 (neg2 b6) b48 b47
  have b40 : ¬ v 40 := u5x0 (d13618 v h) b70 b47 (neg2 b6) b48
  have b29 : ¬ v 29 := u5x0 (d13623 v h) b70 (neg2 b6) b48 b47
  have b41 : ¬ v 41 := u6x1 (d13621 v h) b29 b70 (neg2 b6) b48 b47
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  exact u5x5 h.g29.c4870 (neg2 b61) b29 b76 b83 b90

theorem d13625 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b34 : ¬ v 34 := u4x0 (d13567 v h) (neg2 b6) b48 b47
  have b35 : v 35 := u4x0 (d13592 v h) (neg2 b6) b48 b47
  have b42 : ¬ v 42 := u4x0 (d13593 v h) (neg2 b6) b48 b47
  have b70 : v 70 := u4x0 (d13624 v h) (neg2 b6) b48 b47
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b43 : v 43 := u4x0 h.g23.c4031 b47 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 (d12586 v h) (neg2 b70) b47 b48
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b44 : v 44 := u4x0 h.g23.c4058 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b31 : ¬ v 31 := u4x0 h.g3.c414 (neg2 b45) (neg2 b35) (neg2 b49)
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b30 : ¬ v 30 := u4x0 h.g3.c410 (neg2 b44) (neg2 b35) (neg2 b49)
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b88 : ¬ v 88 := u5x0 h.g22.c3900 b39 b56 b63 b42
  have b24 : v 24 := u4x0 h.g33.c5866 b31 b38 b88
  have b23 : v 23 := u4x0 h.g32.c5218 b30 b37 b88
  exact u4x4 h.g3.c364 (neg2 b23) (neg2 b44) (neg2 b24) (neg2 b45)

theorem d13626 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 78 ∨ v 34 ∨ v 91 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  exact u4x4 (d11711 v h) (neg2 b64) b91 (neg2 b78) b29

theorem d13627 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 88 ∨ ¬ v 45 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b24 : v 24 := u4x0 h.g33.c5866 b31 b38 b88
  exact u4x4 h.g3.c372 (neg2 b24) (neg2 b45) (neg2 b28) (neg2 b49)

theorem d13630 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 3 ∨ v 38 ∨ v 4 ∨ v 39 ∨ ¬ v 45 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : v 32 := u4x1 h.g35.c6460 b4 b39 b85
  have b31 : v 31 := u4x1 h.g33.c5812 b3 b38 b85
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d13631 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b43 : v 43 := u4x0 h.g23.c4031 b47 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 (d12586 v h) (neg2 b70) b47 b48
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b50 : ¬ v 50 := u5x0 h.g43.c7680 b6 b75 b82 b48
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b88 : ¬ v 88 := u5x0 h.g22.c3900 b39 b56 b63 b42
  have b29 : ¬ v 29 := u6x0 (d13627 v h) b88 (neg2 b45) (neg2 b43) (neg2 b49) b42
  have b85 : v 85 := u7x0 (d13630 v h) b3 b38 b4 b39 (neg2 b45) (neg2 b46)
  have b64 : ¬ v 64 := u4x0 (d11560 v h) b56 (neg2 b85) b6
  have b57 : ¬ v 57 := u4x0 (d11642 v h) b76 b83 (neg2 b85)
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d13632 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 85 ∨ v 29 ∨ v 70 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b5 : v 5 := u4x1 (d11663 v h) b6 (neg2 b85) b70
  have b56 : v 56 := u4x0 (d11566 v h) b6 b70 (neg2 b85)
  have b50 : ¬ v 50 := u4x0 (d11662 v h) b6 (neg2 b85) b70
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b82 : ¬ v 82 := u6x1 (d11024 v h) b33 b29 (neg2 b85) b47 b70
  exact u4x4 h.g44.c7842 (neg2 b56) b48 b75 b82

theorem d13633 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 61 ∨ ¬ v 90 ∨ v 87 ∨ ¬ v 69 ∨ ¬ v 83 ∨ v 39 ∨ v 38 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u5x0 h.g20.c3684 b38 b54 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b74 : ¬ v 74 := u5x0 h.g20.c3711 b39 b54 b61 b42
  have b20 : v 20 := u4x0 h.g42.c7627 b73 (neg2 b83) b87
  have b21 : v 21 := u4x0 h.g46.c8116 b73 b42 b87
  have b91 : v 91 := u4x3 h.g38.c7036 (neg2 b69) b39 b77
  have b28 : v 28 := u4x0 h.g46.c8144 b74 b42 (neg2 b91)
  have b27 : v 27 := u4x0 h.g42.c7655 b74 (neg2 b83) (neg2 b90)
  exact u4x4 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21) (neg2 b28)

theorem d13634 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 39 ∨ v 38 ∨ ¬ v 45 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u7x0 (d13630 v h) b3 b38 b4 b39 (neg2 b45) (neg2 b46)
  have b50 : ¬ v 50 := u4x0 (d11662 v h) b6 (neg2 b85) b70
  have b56 : v 56 := u4x0 (d11566 v h) b6 b70 (neg2 b85)
  have b57 : v 57 := u6x0 (d13632 v h) (neg2 b85) b29 b70 b48 b47
  have b78 : ¬ v 78 := u4x1 (d11535 v h) (neg2 b57) b29 (neg2 b85)
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b75 : v 75 := u4x2 h.g44.c7845 (neg2 b56) b48 (neg2 b83)
  have b87 : ¬ v 87 := u5x4 h.g33.c6065 (neg2 b57) b3 b76 b38
  have b90 : v 90 := u5x4 h.g36.c6712 (neg2 b57) b4 b76 b39
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b61 : ¬ v 61 := u4x2 h.g15.c3038 b29 b50 (neg2 b68)
  have b54 : v 54 := u9x0 (d13633 v h) b61 (neg2 b90) b87 (neg2 b69) (neg2 b83) b39 b38 b42
  have b63 : v 63 := u5x3 h.g17.c3341 (neg2 b85) b29 (neg2 b54) (neg2 b68)
  have b82 : v 82 := u5x3 h.g28.c4691 (neg2 b54) b29 (neg2 b71) (neg2 b85)
  exact u4x4 h.g40.c7359 (neg2 b63) b47 b76 (neg2 b82)

theorem d13635 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 57 ∨ v 46 ∨ v 39 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b76 : v 76 := u5x2 h.g36.c6714 (neg2 b57) b4 b39 b46
  have b71 : v 71 := u4x1 h.g34.c6444 b4 b39 b46
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b68 : v 68 := u6x0 (d12550 v h) (neg2 b76) (neg2 b49) b6 (neg2 b7) b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7584 b6 (neg2 b76) b48
  have b78 : v 78 := u4x2 h.g42.c7581 b6 (neg2 b76) b48
  have b90 : v 90 := u4x3 (d11630 v h) b83 (neg2 b57) (neg2 b71)
  have b91 : v 91 := u5x4 h.g31.c5071 (neg2 b68) b29 (neg2 b71) (neg2 b78)
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b5 : v 5 := u4x2 h.g8.c1060 (neg2 b90) b6 b70
  have b28 : v 28 := u4x0 h.g46.c8144 b74 b42 (neg2 b91)
  have b75 : v 75 := u4x2 h.g36.c6687 (neg2 b56) b46 b39
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u5x5 h.g41.c7476 (neg2 b67) b26 (neg2 b75) (neg2 b82) b47

theorem d13636 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 4 ∨ ¬ v 57 ∨ v 46 ∨ v 39 ∨ v 38 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b77 : v 77 := u4x2 h.g38.c7038 (neg2 b69) b39 b46
  have b32 : v 32 := u4x2 h.g38.c7056 (neg2 b69) b39 b46
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b73 : ¬ v 73 := u4x2 h.g34.c6397 (neg2 b69) b38 b91
  have b19 : v 19 := u4x0 h.g38.c7143 b73 (neg2 b82) b47
  have b18 : v 18 := u4x0 h.g35.c6498 b73 b39 b46
  have b5 : ¬ v 5 := u4x2 h.g0.c37 (neg2 b4) (neg2 b18) (neg2 b19)
  have b33 : ¬ v 33 := u4x3 h.g2.c268 (neg2 b18) (neg2 b32) (neg2 b19)
  exact u5x5 h.g39.c7215 (neg2 b57) b5 b33 (neg2 b82) b47

theorem d13637 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 57 ∨ v 3 ∨ v 38 ∨ v 29 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u4x1 (d11718 v h) (neg2 b57) b90 b29
  have b76 : v 76 := u5x2 h.g33.c6064 (neg2 b57) b3 b38 b90
  exact u4x4 h.g42.c7581 b6 (neg2 b76) b78 b48

theorem d13638 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 46 ∨ v 39 ∨ v 3 ∨ v 38 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b4 : v 4 := u9x0 (d13635 v h) (neg2 b57) b46 b39 b29 (neg2 b49) b42 b48 b47
  have b82 : ¬ v 82 := u9x0 (d13636 v h) (neg2 b4) (neg2 b57) b46 b39 b38 b42 b48 b47
  have b90 : v 90 := u7x0 (d13637 v h) (neg2 b57) b3 b38 b29 b6 b48
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b5 : v 5 := u4x2 h.g8.c1060 (neg2 b90) b6 b70
  have b75 : v 75 := u4x2 h.g36.c6687 (neg2 b56) b46 b39
  have b32 : v 32 := u4x2 h.g36.c6705 (neg2 b56) b46 b39
  have b76 : ¬ v 76 := u4x2 h.g44.c7851 (neg2 b56) b48 b82
  have b33 : ¬ v 33 := u4x3 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b35 : ¬ v 35 := u4x3 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7)
  have b62 : ¬ v 62 := u4x0 h.g37.c6849 b39 b76 b46
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  exact u4x4 h.g41.c7509 (neg2 b68) b33 b84 b47

theorem d13639 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 45 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b85 : ¬ v 85 := u6x1 (d13632 v h) b57 b29 b70 b48 b47
  have b31 : v 31 := u4x1 h.g33.c5812 b3 b38 b85
  have b71 : v 71 := u4x1 h.g33.c5794 b3 b38 b85
  have b73 : ¬ v 73 := u4x1 h.g33.c5803 b3 b38 b85
  have b35 : ¬ v 35 := u4x2 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b49)
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b66 : v 66 := u4x3 h.g4.c484 b3 (neg2 b50) b6
  have b87 : ¬ v 87 := u5x0 h.g7.c970 b3 (neg2 b50) b6 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b15 : v 15 := u5x1 h.g10.c1820 (neg2 b71) b54 b61 (neg2 b66)
  have b21 : v 21 := u4x0 h.g46.c8116 b73 b42 b87
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d13640 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 57 ∨ v 38 ∨ ¬ v 45 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b46 : ¬ v 46 := u9x0 (d13634 v h) b39 b38 (neg2 b45) b29 (neg2 b49) b42 b48 b47
  exact u10x10 (d13638 v h) (neg2 b57) b46 b39 b3 b38 b29 (neg2 b49) b42 b48 b47

theorem d13641 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 85 ∨ ¬ v 71 ∨ v 73 ∨ v 35 ∨ ¬ v 45 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b57 : v 57 := u8x0 (d13639 v h) (neg2 b45) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b90 : v 90 := u7x0 (d13637 v h) (neg2 b57) b3 b38 b29 b6 b48
  have b50 : ¬ v 50 := u5x0 (d12370 v h) (neg2 b90) b47 b6 b48
  have b34 : v 34 := u4x2 h.g15.c3042 b29 b50 b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b39 : v 39 := u9x0 (d13640 v h) (neg2 b57) b38 (neg2 b45) b29 (neg2 b49) b42 b48 b47
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b5 : v 5 := u4x2 h.g8.c1060 (neg2 b90) b6 b70
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b21 : v 21 := u4x0 h.g46.c8116 b73 b42 b87
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b40 : v 40 := u4x2 h.g39.c7146 b19 b73 b47
  have b20 : v 20 := u4x1 h.g12.c2356 (neg2 b90) b19 b70
  have b82 : ¬ v 82 := u4x2 h.g38.c7143 b19 b73 b47
  have b78 : ¬ v 78 := u4x2 h.g27.c4540 b15 b29 b87
  have b68 : v 68 := u5x4 h.g10.c1837 (neg2 b71) b15 b19 b61
  have b66 : ¬ v 66 := u5x4 h.g10.c1838 (neg2 b71) b15 b19 b61
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b76 : ¬ v 76 := u4x2 h.g44.c7851 (neg2 b56) b48 b82
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b32 : v 32 := u4x2 h.g36.c6699 (neg2 b56) b46 b82
  have b52 : v 52 := u4x1 h.g4.c475 b3 b6 b66
  have b83 : v 83 := u5x3 h.g36.c6708 (neg2 b57) b4 b76 b46
  have b41 : ¬ v 41 := u8x2 (d12519 v h) b4 (neg2 b57) b46 b85 b76 b78 (neg2 b34)
  have b26 : v 26 := u4x1 h.g13.c2594 (neg2 b75) b61 (neg2 b67)
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b89 : v 89 := u5x4 h.g28.c4645 (neg2 b52) b15 b29 b82
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b55 : ¬ v 55 := u4x1 h.g19.c3590 b38 b41 (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b84 : v 84 := u5x3 h.g41.c7499 (neg2 b68) b33 (neg2 b75) (neg2 b89)
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b53 : ¬ v 53 := u4x2 h.g13.c2640 (neg2 b77) b28 b61
  have b60 : ¬ v 60 := u4x3 h.g14.c2823 (neg2 b84) b28 b55
  have b14 : ¬ v 14 := u7x0 (d12445 v h) (neg2 b20) (neg2 b21) b50 b64 (neg2 b43) (neg2 b49)
  have b11 : v 11 := u4x0 h.g8.c1146 b53 b60 b14
  have b12 : v 12 := u4x1 h.g9.c1299 (neg2 b75) b61 b14
  exact u4x4 h.g1.c205 (neg2 b11) (neg2 b39) (neg2 b12) (neg2 b40)

theorem d13642 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 34 ∨ v 46 ∨ ¬ v 39 ∨ ¬ v 56 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b68 : v 68 := u6x0 (d12550 v h) (neg2 b76) (neg2 b49) b6 (neg2 b7) b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7584 b6 (neg2 b76) b48
  have b41 : v 41 := u4x2 h.g42.c7587 b6 (neg2 b76) b48
  have b78 : v 78 := u4x2 h.g42.c7581 b6 (neg2 b76) b48
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b33 : v 33 := u4x1 h.g41.c7512 (neg2 b68) (neg2 b82) b47
  have b32 : ¬ v 32 := u4x0 h.g3.c395 (neg2 b39) (neg2 b34) (neg2 b41)
  have b91 : v 91 := u4x3 h.g31.c5080 (neg2 b68) b29 (neg2 b78)
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b63 : ¬ v 63 := u4x0 h.g37.c6888 b46 b32 b83
  exact u5x5 h.g22.c3998 (neg2 b91) b42 b40 b63 (neg2 b69)

theorem d13643 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 82 ∨ v 15 ∨ v 19 ∨ v 38 ∨ v 29 ∨ v 70 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : ¬ v 59 := u5x3 h.g11.c2218 (neg2 b85) b15 b19 b70
  have b52 : ¬ v 52 := u5x0 h.g28.c4646 b15 b29 b82 (neg2 b85)
  exact u4x4 h.g19.c3576 b38 b52 b59 b42

theorem d13644 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 35 ∨ ¬ v 45 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b57 : v 57 := u8x0 (d13639 v h) (neg2 b45) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b90 : v 90 := u7x0 (d13637 v h) (neg2 b57) b3 b38 b29 b6 b48
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b39 : v 39 := u9x0 (d13640 v h) (neg2 b57) b38 (neg2 b45) b29 (neg2 b49) b42 b48 b47
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b50 : ¬ v 50 := u5x0 (d12370 v h) (neg2 b90) b47 b6 b48
  have b34 : v 34 := u4x2 h.g15.c3042 b29 b50 b35
  have b76 : ¬ v 76 := u10x0 (d13642 v h) (neg2 b34) b46 (neg2 b39) (neg2 b56) b29 (neg2 b49) b42 b48 b47
  have b87 : ¬ v 87 := u5x4 h.g33.c6065 (neg2 b57) b3 b76 b38
  have b5 : v 5 := u4x2 h.g8.c1060 (neg2 b90) b6 b70
  have b21 : v 21 := u4x0 h.g46.c8116 b73 b42 b87
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b82 : ¬ v 82 := u4x2 h.g38.c7143 b19 b73 b47
  have b80 : v 80 := u4x2 h.g38.c7138 b19 b73 b87
  have b85 : ¬ v 85 := u8x0 (d13643 v h) b82 b15 b19 b38 b29 b70 b42
  have b71 : v 71 := u4x1 h.g33.c5791 b3 (neg2 b80) b85
  exact u12x12 (d13641 v h) b87 b85 (neg2 b71) b73 b35 (neg2 b45) b29 (neg2 b43) (neg2 b49) b42 b48 b47

theorem d13645 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 45 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b57 : v 57 := u8x0 (d13639 v h) (neg2 b45) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b39 : v 39 := u9x0 (d13640 v h) (neg2 b57) b38 (neg2 b45) b29 (neg2 b49) b42 b48 b47
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b90 : v 90 := u7x0 (d13637 v h) (neg2 b57) b3 b38 b29 b6 b48
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b50 : ¬ v 50 := u5x0 (d12370 v h) (neg2 b90) b47 b6 b48
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b34 : v 34 := u4x2 h.g15.c3042 b29 b50 b35
  have b76 : ¬ v 76 := u10x0 (d13642 v h) (neg2 b34) b46 (neg2 b39) (neg2 b56) b29 (neg2 b49) b42 b48 b47
  have b73 : v 73 := u9x0 (d13644 v h) b35 (neg2 b45) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b54 : v 54 := u5x2 h.g20.c3684 (neg2 b73) b38 b61 b42
  have b85 : v 85 := u4x3 h.g33.c5803 b3 (neg2 b73) b38
  have b82 : v 82 := u4x2 h.g28.c4700 (neg2 b54) b29 (neg2 b85)
  have b63 : v 63 := u5x3 h.g17.c3342 (neg2 b85) b29 (neg2 b54) b35
  exact u4x4 h.g40.c7359 (neg2 b63) b47 b76 (neg2 b82)

theorem d13646 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b57 : v 57 := u8x0 (d13639 v h) (neg2 b45) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b90 : v 90 := u7x0 (d13637 v h) (neg2 b57) b3 b38 b29 b6 b48
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b5 : v 5 := u4x2 h.g8.c1060 (neg2 b90) b6 b70
  have b39 : v 39 := u9x0 (d13640 v h) (neg2 b57) b38 (neg2 b45) b29 (neg2 b49) b42 b48 b47
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b35 : v 35 := u8x0 (d13645 v h) (neg2 b45) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b31 : ¬ v 31 := u4x0 h.g3.c414 (neg2 b45) (neg2 b35) (neg2 b49)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b85 : v 85 := u4x3 h.g33.c5812 b3 b31 b38
  have b34 : v 34 := u4x1 h.g18.c3490 (neg2 b90) b33 b70
  have b82 : ¬ v 82 := u6x1 (d11024 v h) b33 b29 (neg2 b85) b47 b70
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b32 : v 32 := u4x2 h.g36.c6699 (neg2 b56) b46 b82
  have b54 : ¬ v 54 := u4x0 h.g28.c4700 b29 b82 (neg2 b85)
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b41 : ¬ v 41 := u4x3 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34)
  exact u5x5 (d12381 v h) b41 b54 (neg2 b69) b48 b42

theorem d13648 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 38 ∨ v 45 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b69 : ¬ v 69 := u4x0 h.g34.c6408 b38 b31 b45
  have b54 : ¬ v 54 := u4x0 h.g33.c6003 b31 b38 b45
  have b55 : ¬ v 55 := u4x0 h.g33.c6030 b38 b31 b45
  have b68 : ¬ v 68 := u4x0 h.g34.c6381 b31 b38 b45
  have b78 : ¬ v 78 := u4x1 (d11575 v h) b69 b6 b55
  have b71 : ¬ v 71 := u4x0 (d11659 v h) b54 b68 b6
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d13649 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ v 64 ∨ v 3 ∨ v 45 ∨ v 29 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b33 : ¬ v 33 := u4x1 h.g2.c271 (neg2 b19) (neg2 b20) (neg2 b34)
  have b57 : ¬ v 57 := u5x0 h.g33.c6060 b3 b76 b83 b45
  exact u4x4 h.g15.c3052 b29 b33 b57 b64

theorem d13650 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 64 ∨ ¬ v 68 ∨ v 73 ∨ v 3 ∨ v 45 ∨ v 29 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b80 : ¬ v 80 := u5x0 h.g25.c4381 b45 b47 b48 b69
  have b20 : v 20 := u4x0 h.g42.c7626 b73 b80 b48
  have b19 : v 19 := u4x0 h.g38.c7140 b73 b80 b47
  have b78 : v 78 := u10x0 (d13649 v h) (neg2 b19) (neg2 b20) b83 b64 b3 b45 b29 b6 b48
  have b91 : v 91 := u4x3 h.g31.c5080 (neg2 b68) b29 (neg2 b78)
  have b5 : v 5 := u4x2 (d11665 v h) b69 (neg2 b78) b6
  have b21 : v 21 := u4x0 h.g46.c8117 b73 b42 (neg2 b91)
  exact u4x4 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7) (neg2 b21)

theorem d13651 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 35 ∨ v 38 ∨ v 45 ∨ v 29 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b31 : v 31 := u5x0 (d13648 v h) b38 b45 b6 b48
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  have b73 : ¬ v 73 := u4x1 h.g33.c5805 b3 b38 b45
  have b71 : v 71 := u4x1 h.g33.c5796 b3 b38 b45
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b69 : v 69 := u10x0 (d13650 v h) b64 (neg2 b68) b73 b3 b45 b29 b42 b48 b47
  have b77 : v 77 := u4x2 h.g34.c6390 (neg2 b69) b38 b45
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b50 : v 50 := u4x1 h.g15.c3037 b29 (neg2 b61) b64
  have b33 : v 33 := u4x1 h.g15.c3056 b29 (neg2 b61) (neg2 b68)
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b75 : v 75 := u5x2 h.g33.c5877 (neg2 b50) b3 b38 b45
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  exact u4x4 h.g38.c7095 b5 (neg2 b75) b78 b47

theorem d13652 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 54 ∨ ¬ v 35 ∨ v 38 ∨ v 45 ∨ v 29 ∨ ¬ v 49 ∨ v 70 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b31 : v 31 := u5x0 (d13648 v h) b38 b45 b6 b48
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  have b71 : v 71 := u4x1 h.g33.c5796 b3 b38 b45
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b63 : ¬ v 63 := u4x0 h.g34.c6228 b45 b76 b38
  have b57 : ¬ v 57 := u5x0 h.g33.c6066 b3 b76 b38 b45
  have b85 : ¬ v 85 := u5x0 h.g17.c3340 b29 (neg2 b54) b63 b70
  have b68 : ¬ v 68 := u4x3 h.g15.c3044 b29 (neg2 b54) b57
  have b64 : v 64 := u4x3 h.g15.c3043 b29 (neg2 b54) b57
  have b46 : ¬ v 46 := u6x0 (d12518 v h) (neg2 b7) b85 (neg2 b49) b78 (neg2 b35)
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b50 : ¬ v 50 := u4x2 (d11683 v h) (neg2 b71) b68 b6
  have b52 : v 52 := u4x1 h.g4.c476 b3 b6 (neg2 b64)
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b74 : ¬ v 74 := u5x0 h.g24.c4219 b46 b47 b48 b68
  have b22 : v 22 := u4x0 h.g12.c2387 b50 b57 (neg2 b67)
  have b15 : v 15 := u4x0 h.g10.c1739 b50 b57 (neg2 b66)
  have b17 : v 17 := u5x1 h.g33.c5931 (neg2 b52) b75 b38 b45
  have b24 : v 24 := u4x0 h.g33.c5850 b74 b38 b45
  exact u4x4 h.g2.c233 (neg2 b15) (neg2 b22) (neg2 b17) (neg2 b24)

theorem d13653 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 38 ∨ v 45 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b54 : v 54 := u8x0 (d13651 v h) (neg2 b35) b38 b45 b29 b42 b48 b47
  have b78 : v 78 := u10x0 (d13652 v h) (neg2 b54) (neg2 b35) b38 b45 b29 (neg2 b49) b70 b48 b47
  have b89 : v 89 := u4x3 h.g28.c4702 (neg2 b54) b29 (neg2 b78)
  have b5 : v 5 := u4x1 h.g8.c1033 (neg2 b89) b6 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b76 : v 76 := u4x2 h.g34.c6228 (neg2 b63) b45 b38
  exact u4x4 h.g42.c7584 b6 (neg2 b76) (neg2 b83) b48

theorem d13654 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 91 ∨ ¬ v 54 ∨ v 35 ∨ v 38 ∨ v 45 ∨ v 29 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u5x3 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b35
  have b68 : ¬ v 68 := u4x0 h.g31.c5080 b29 (neg2 b78) b91
  have b76 : v 76 := u4x2 h.g34.c6201 (neg2 b62) b38 b45
  exact u4x4 h.g25.c4273 (neg2 b76) b48 b47 b68

theorem d13655 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 35 ∨ v 38 ∨ v 45 ∨ v 29 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b31 : v 31 := u5x0 (d13648 v h) b38 b45 b6 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b5 : v 5 := u4x1 h.g8.c1033 (neg2 b89) b6 b70
  have b78 : ¬ v 78 := u9x0 (d13654 v h) b91 (neg2 b54) b35 b38 b45 b29 b48 b47
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b63 : ¬ v 63 := u4x0 h.g34.c6228 b45 b76 b38
  have b3 : v 3 := u5x1 h.g33.c6066 (neg2 b57) b76 b38 b45
  have b33 : v 33 := u4x1 h.g18.c3457 (neg2 b89) b63 b70
  exact u4x4 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5) (neg2 b33)

theorem d13656 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 63 ∨ v 62 ∨ ¬ v 34 ∨ v 35 ∨ v 38 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b41 : v 41 := u4x2 h.g19.c3591 b38 (neg2 b55) b42
  have b40 : v 40 := u5x1 h.g22.c3936 (neg2 b89) (neg2 b55) b63 b42
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d13657 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 54 ∨ v 35 ∨ v 38 ∨ ¬ v 66 ∨ v 45 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b62 : ¬ v 62 := u4x0 h.g34.c6201 b38 b76 b45
  have b63 : ¬ v 63 := u4x0 h.g34.c6228 b45 b76 b38
  have b84 : ¬ v 84 := u7x0 (d13656 v h) b63 b62 (neg2 b34) b35 b38 b42
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b61 : ¬ v 61 := u4x0 h.g48.c8486 b35 b42 (neg2 b91)
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b15 : v 15 := u5x1 h.g10.c1820 (neg2 b71) b54 b61 (neg2 b66)
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d13658 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 78 ∨ v 35 ∨ v 38 ∨ v 45 ∨ v 29 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b75 : v 75 := u4x2 h.g33.c6012 (neg2 b55) b38 b45
  have b68 : ¬ v 68 := u4x0 h.g31.c5080 b29 (neg2 b78) b91
  exact u4x4 h.g24.c4246 (neg2 b75) b47 b48 b68

theorem d13659 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b35 : ¬ v 35 := u8x0 (d13653 v h) b38 b45 b29 (neg2 b49) b42 b48 b47
  have b54 : ¬ v 54 := u8x0 (d13655 v h) b35 b38 b45 b29 b42 b48 b47
  have b78 : v 78 := u12x0 (d13657 v h) b54 b35 b38 (neg2 b66) b45 b29 (neg2 b43) (neg2 b49) b42 b6 b48
  have b55 : ¬ v 55 := u9x0 (d13658 v h) (neg2 b78) b35 b38 b45 b29 b42 b48 b47
  have b61 : ¬ v 61 := u5x3 h.g16.c3147 (neg2 b78) b29 b55 b35
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  exact u4x4 h.g34.c6390 (neg2 b69) b38 b77 b45

theorem d13660 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 54 ∨ ¬ v 78 ∨ v 35 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b34 : v 34 := u5x3 h.g16.c3150 (neg2 b78) b29 b55 b35
  have b61 : ¬ v 61 := u5x3 h.g16.c3147 (neg2 b78) b29 b55 b35
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b62 : v 62 := u5x3 h.g16.c3144 (neg2 b78) b29 b55 b35
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b41 : v 41 := u5x0 (d12381 v h) b54 (neg2 b69) b48 b42
  have b40 : v 40 := u5x0 (d13608 v h) (neg2 b69) b61 b42 b47
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b15 : v 15 := u5x1 h.g30.c5008 (neg2 b66) b77 (neg2 b78) b91
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b39 : v 39 := u4x1 h.g38.c7036 (neg2 b69) b77 b91
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  have b19 : ¬ v 19 := u3x1 (d13240 v h) (neg2 b15) (neg2 b40)
  have b18 : ¬ v 18 := u3x0 (d13232 v h) (neg2 b15) (neg2 b39)
  have b59 : v 59 := u4x2 h.g15.c3108 b31 b33 b35
  exact u4x4 h.g10.c1815 b18 b19 (neg2 b59) b21

theorem d13661 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 78 ∨ v 35 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b68 : ¬ v 68 := u4x0 h.g31.c5080 b29 (neg2 b78) b91
  have b15 : v 15 := u5x1 h.g30.c5026 (neg2 b66) b29 (neg2 b78) b91
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  have b17 : ¬ v 17 := u3x0 (d13246 v h) (neg2 b15) (neg2 b38)
  have b41 : v 41 := u4x1 h.g44.c7821 (neg2 b55) b75 b48
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b20 : ¬ v 20 := u3x1 (d13241 v h) (neg2 b15) (neg2 b41)
  have b19 : ¬ v 19 := u3x1 (d13240 v h) (neg2 b15) (neg2 b40)
  exact u5x5 h.g12.c2276 (neg2 b87) b17 b19 b20 (neg2 b66)

theorem d13662 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 35 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b55 : ¬ v 55 := u9x0 (d13661 v h) (neg2 b78) b35 b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b34 : v 34 := u5x3 h.g16.c3150 (neg2 b78) b29 b55 b35
  have b62 : v 62 := u5x3 h.g16.c3144 (neg2 b78) b29 b55 b35
  have b64 : ¬ v 64 := u4x1 (d11675 v h) (neg2 b78) b55 b6
  have b54 : v 54 := u10x1 (d13660 v h) b55 (neg2 b78) b35 b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b68 : ¬ v 68 := u4x0 h.g31.c5080 b29 (neg2 b78) b91
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b73 : ¬ v 73 := u5x0 h.g24.c4192 b45 b47 b48 b68
  have b80 : ¬ v 80 := u4x3 h.g33.c6036 (neg2 b56) b45 b75
  have b33 : v 33 := u11x9 (d12522 v h) b70 b75 b76 (neg2 b90) b47 (neg2 b89) (neg2 b57) (neg2 b54) b6 b48
  exact u6x6 (d8596 v h) b73 (neg2 b34) (neg2 b33) b80 (neg2 b89) (neg2 b90)

theorem d13663 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 35 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b78 : ¬ v 78 := u8x0 (d13662 v h) b35 b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b5 : v 5 := u4x1 h.g8.c1033 (neg2 b89) b6 b70
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b73 : ¬ v 73 := u4x1 h.g33.c5799 b3 b78 b45
  have b80 : ¬ v 80 := u5x3 h.g33.c6063 (neg2 b57) b3 b76 b45
  have b83 : v 83 := u5x3 h.g33.c6060 (neg2 b57) b3 b76 b45
  have b41 : ¬ v 41 := u4x3 h.g3.c392 (neg2 b31) (neg2 b38) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b40)
  have b20 : v 20 := u4x0 h.g42.c7626 b73 b80 b48
  have b19 : v 19 := u4x0 h.g38.c7140 b73 b80 b47
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b15 : ¬ v 15 := u3x0 (d13240 v h) (neg2 b19) (neg2 b40)
  have b55 : ¬ v 55 := u5x2 h.g21.c3806 (neg2 b77) b42 b41 (neg2 b69)
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b84 : v 84 := u5x3 h.g30.c5014 (neg2 b66) b15 (neg2 b71) b91
  have b64 : ¬ v 64 := u5x4 h.g6.c851 (neg2 b83) b6 b55 (neg2 b57)
  have b56 : v 56 := u5x2 h.g7.c961 (neg2 b87) b3 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c970 (neg2 b87) b3 b6 b70
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b26 : ¬ v 26 := u6x1 (d13427 v h) (neg2 b19) b50 b64 (neg2 b20) (neg2 b40)
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  have b60 : ¬ v 60 := u4x2 h.g14.c2974 (neg2 b89) b26 b70
  have b81 : v 81 := u4x2 h.g39.c7185 b26 b33 b47
  have b32 : v 32 := u4x0 h.g16.c3126 (neg2 b54) b60 b35
  have b46 : v 46 := u4x1 h.g37.c6873 (neg2 b63) b76 (neg2 b81)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b88 : ¬ v 88 := u5x4 h.g36.c6713 (neg2 b57) b4 b76 b39
  have b74 : ¬ v 74 := u4x2 h.g38.c7045 (neg2 b69) b39 b91
  have b37 : v 37 := u7x0 (d12862 v h) b88 b74 (neg2 b27) (neg2 b68) (neg2 b34) b91
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b44 : ¬ v 44 := u3x0 (d13259 v h) (neg2 b37) (neg2 b43)
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b37) (neg2 b31) (neg2 b38)
  exact u4x4 h.g31.c5160 b2 b30 b78 b44

theorem d13664 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 55 ∨ v 54 ∨ v 76 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 38 ∨ ¬ v 66 ∨ v 45 ∨ v 42 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b77 : ¬ v 77 := u4x0 h.g21.c3795 b42 b54 (neg2 b62)
  have b40 : v 40 := u4x1 h.g40.c7335 (neg2 b62) b76 b47
  have b15 : v 15 := u5x1 h.g10.c1820 (neg2 b71) b54 b61 (neg2 b66)
  have b17 : ¬ v 17 := u3x0 (d13246 v h) (neg2 b15) (neg2 b38)
  have b19 : ¬ v 19 := u3x1 (d13240 v h) (neg2 b15) (neg2 b40)
  have b73 : ¬ v 73 := u5x0 h.g10.c1874 b17 b54 b61 (neg2 b66)
  have b80 : ¬ v 80 := u5x3 h.g34.c6306 (neg2 b66) b17 b77 b45
  exact u4x4 h.g38.c7140 b19 b73 b80 b47

theorem d13665 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 54 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 66 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u4x0 h.g48.c8486 b35 b42 (neg2 b91)
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b15 : v 15 := u5x1 h.g10.c1820 (neg2 b71) b54 b61 (neg2 b66)
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d13666 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b78 : ¬ v 78 := u8x0 (d13662 v h) b35 b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b54 : ¬ v 54 := u8x0 (d13663 v h) b35 b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b91 : ¬ v 91 := u8x0 (d13665 v h) b54 (neg2 b71) b35 (neg2 b66) (neg2 b43) (neg2 b49) b42
  have b84 : v 84 := u4x2 h.g31.c5077 (neg2 b68) b29 b91
  have b55 : v 55 := u11x1 (d13664 v h) (neg2 b84) b54 b76 (neg2 b71) b35 (neg2 b38) (neg2 b66) b45 b42 b47
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b5 : v 5 := u4x1 h.g8.c1033 (neg2 b89) b6 b70
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b73 : ¬ v 73 := u4x1 h.g33.c5799 b3 b78 b45
  have b69 : v 69 := u10x0 (d13650 v h) b64 (neg2 b68) b73 b3 b45 b29 b42 b48 b47
  have b41 : ¬ v 41 := u4x3 h.g3.c392 (neg2 b31) (neg2 b38) (neg2 b34)
  exact u5x5 (d12381 v h) b41 b54 (neg2 b69) b48 b42

theorem d13667 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 73 ∨ v 54 ∨ v 78 ∨ ¬ v 38 ∨ v 45 ∨ v 29 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b69 : v 69 := u10x0 (d13650 v h) b64 (neg2 b68) b73 b3 b45 b29 b42 b48 b47
  have b41 : ¬ v 41 := u4x3 h.g3.c392 (neg2 b31) (neg2 b38) (neg2 b34)
  exact u5x5 (d12381 v h) b41 b54 (neg2 b69) b48 b42

theorem d13668 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 55 ∨ v 78 ∨ v 70 ∨ v 42 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  exact u4x4 h.g47.c8305 (neg2 b55) b42 b75 b89

theorem d13669 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 5 ∨ v 91 ∨ v 54 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 45 ∨ v 29 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b3 : v 3 := u10x0 (d13667 v h) b73 b54 b78 (neg2 b38) b45 b29 b42 b48 b47
  have b31 : ¬ v 31 := u4x1 h.g0.c78 (neg2 b3) (neg2 b7) (neg2 b35)
  have b80 : ¬ v 80 := u4x2 h.g34.c6378 (neg2 b68) b31 b45
  have b20 : v 20 := u4x0 h.g42.c7626 b73 b80 b48
  have b19 : v 19 := u4x0 h.g38.c7140 b73 b80 b47
  have b33 : ¬ v 33 := u4x1 h.g2.c271 (neg2 b19) (neg2 b20) (neg2 b34)
  have b40 : ¬ v 40 := u4x3 h.g0.c97 (neg2 b3) (neg2 b38) (neg2 b5)
  exact u4x4 h.g41.c7513 (neg2 b68) b33 b40 b91

theorem d13670 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 91 ∨ v 54 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 45 ∨ v 29 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b73 : v 73 := u12x0 (d13669 v h) (neg2 b5) b91 b54 b78 (neg2 b35) (neg2 b38) b45 b29 b42 b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b3 : v 3 := u4x0 h.g33.c5799 (neg2 b73) b78 b45
  have b40 : v 40 := u4x2 h.g41.c7513 (neg2 b68) b33 b91
  exact u4x4 h.g0.c97 (neg2 b3) (neg2 b38) (neg2 b5) (neg2 b40)

theorem d13671 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 54 ∨ v 78 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b35 : v 35 := u7x0 (d13666 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b84 : v 84 := u4x2 h.g31.c5077 (neg2 b68) b29 b91
  have b5 : ¬ v 5 := u11x0 (d13670 v h) b91 b54 b78 (neg2 b35) (neg2 b38) b45 b29 b42 b48 b47
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b33 : v 33 := u4x1 h.g38.c7104 b5 b78 b47
  have b55 : ¬ v 55 := u7x1 (d13668 v h) b5 b78 b70 b42 b6 b47
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b21 : v 21 := u4x1 h.g11.c2172 (neg2 b84) b55 b62
  have b19 : ¬ v 19 := u4x0 h.g2.c272 (neg2 b33) (neg2 b21) (neg2 b35)
  have b20 : ¬ v 20 := u4x0 h.g2.c273 (neg2 b34) (neg2 b21) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  exact u4x4 h.g10.c1763 b15 b19 b20 (neg2 b66)

theorem d13672 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 46 ∨ ¬ v 33 ∨ v 75 ∨ v 89 ∨ v 5 ∨ ¬ v 91 ∨ ¬ v 68 ∨ v 76 ∨ ¬ v 34 ∨ v 29 ∨ v 42 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b50 : ¬ v 50 := u4x1 (d11716 v h) b89 b82 b29
  have b56 : ¬ v 56 := u5x0 h.g36.c6679 b46 b75 b82 b89
  have b57 : v 57 := u4x2 h.g15.c3035 b29 b50 (neg2 b68)
  have b41 : v 41 := u4x3 h.g22.c3987 (neg2 b91) b42 b56
  have b40 : v 40 := u5x3 h.g39.c7200 (neg2 b57) b5 b76 b47
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d13673 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 91 ∨ v 54 ∨ v 78 ∨ ¬ v 35 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b85 : ¬ v 85 := u4x2 (d11663 v h) b6 b5 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b33 : v 33 := u4x1 h.g38.c7104 b5 b78 b47
  have b46 : ¬ v 46 := u6x0 (d12518 v h) (neg2 b7) b85 (neg2 b49) b78 (neg2 b35)
  have b82 : v 82 := u13x0 (d13672 v h) b46 (neg2 b33) b75 b89 b5 (neg2 b91) (neg2 b68) b76 (neg2 b34) b29 b42 b47
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b63 : ¬ v 63 := u4x0 h.g40.c7359 b47 b76 (neg2 b82)
  have b41 : v 41 := u5x0 (d12381 v h) b54 (neg2 b69) b48 b42
  have b40 : v 40 := u5x2 h.g22.c3998 (neg2 b91) b42 b63 (neg2 b69)
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d13674 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 78 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b35 : v 35 := u7x0 (d13666 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b91 : v 91 := u9x0 (d13671 v h) b54 b78 b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b5 : v 5 := u10x0 (d13673 v h) (neg2 b91) b54 b78 (neg2 b35) b29 (neg2 b49) b42 b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : v 40 := u4x2 h.g41.c7515 (neg2 b68) b33 b47
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b73 : ¬ v 73 := u4x1 h.g33.c5799 b3 b78 b45
  exact u10x10 (d13667 v h) b3 b73 b54 b78 (neg2 b38) b45 b29 b42 b48 b47

theorem d13675 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 5 ∨ ¬ v 54 ∨ v 76 ∨ ¬ v 71 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 45 ∨ v 29 ∨ ¬ v 49 ∨ v 70 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b57 : v 57 := u4x2 h.g15.c3044 b29 (neg2 b54) (neg2 b68)
  have b40 : v 40 := u4x2 h.g41.c7515 (neg2 b68) b33 b47
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b85 : ¬ v 85 := u5x4 h.g28.c4691 (neg2 b54) b29 (neg2 b71) b82
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  have b73 : ¬ v 73 := u4x1 h.g33.c5799 b3 b78 b45
  have b80 : ¬ v 80 := u5x3 h.g33.c6063 (neg2 b57) b3 b76 b45
  have b46 : ¬ v 46 := u6x0 (d12518 v h) (neg2 b7) b85 (neg2 b49) b78 (neg2 b35)
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b19 : v 19 := u4x0 h.g38.c7140 b73 b80 b47
  have b18 : v 18 := u4x0 h.g35.c6492 b73 b80 b46
  have b39 : v 39 := u4x3 h.g37.c6876 (neg2 b63) b46 b76
  exact u4x4 h.g2.c289 (neg2 b18) (neg2 b39) (neg2 b19) (neg2 b40)

theorem d13676 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 73 ∨ v 75 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 45 ∨ v 70 ∨ v 42 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b41 : ¬ v 41 := u4x3 h.g3.c392 (neg2 b31) (neg2 b38) (neg2 b34)
  have b20 : v 20 := u4x0 h.g42.c7632 b73 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b87 : ¬ v 87 := u5x0 h.g7.c961 b3 b56 b6 b70
  exact u4x4 h.g46.c8116 b21 b73 b42 b87

theorem d13677 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 54 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 38 ∨ v 45 ∨ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b68 : ¬ v 68 := u13x0 (d13675 v h) (neg2 b5) (neg2 b54) b76 (neg2 b71) b78 (neg2 b35) (neg2 b38) b45 b29 (neg2 b49) b70 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b73 : ¬ v 73 := u5x0 h.g24.c4192 b45 b47 b48 b68
  have b3 : v 3 := u11x0 (d13676 v h) b73 b75 b78 (neg2 b35) (neg2 b38) b45 b70 b42 b6 b48
  have b31 : ¬ v 31 := u4x1 h.g0.c78 (neg2 b3) (neg2 b7) (neg2 b35)
  have b40 : ¬ v 40 := u4x3 h.g0.c97 (neg2 b3) (neg2 b38) (neg2 b5)
  have b82 : v 82 := u5x3 h.g33.c5979 (neg2 b54) b31 b75 b45
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  exact u4x4 h.g26.c4435 (neg2 b82) b47 b48 b69

theorem d13678 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u7x0 (d13666 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b54 : v 54 := u8x0 (d13674 v h) b78 b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b5 : ¬ v 5 := u11x0 (d13677 v h) (neg2 b54) b78 (neg2 b35) (neg2 b38) b45 b29 (neg2 b49) b42 b48 b47
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  exact u5x5 h.g39.c7197 (neg2 b57) b5 b76 (neg2 b82) b47

theorem d13679 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 78 ∨ v 29 ∨ v 70 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b50 : ¬ v 50 := u4x3 (d11537 v h) b89 (neg2 b78) b29
  have b57 : ¬ v 57 := u4x0 (d11718 v h) (neg2 b78) b90 b29
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d13680 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 89 ∨ v 3 ∨ v 33 ∨ ¬ v 78 ∨ ¬ v 66 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u4x3 (d11537 v h) b89 (neg2 b78) b29
  have b54 : ¬ v 54 := u4x0 h.g28.c4702 b29 (neg2 b78) b89
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b15 : v 15 := u4x0 h.g10.c1739 b50 b57 (neg2 b66)
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  have b73 : ¬ v 73 := u5x0 h.g5.c584 b3 b54 b6 (neg2 b64)
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  exact u4x4 h.g46.c8117 b21 b73 b42 (neg2 b91)

theorem d13681 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ v 54 ∨ v 3 ∨ v 45 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : ¬ v 71 := u4x1 (d11654 v h) (neg2 b57) (neg2 b64) b54
  have b76 : ¬ v 76 := u4x0 h.g5.c665 b6 b54 (neg2 b64)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  exact u5x5 h.g33.c6060 (neg2 b57) b3 b76 b83 b45

theorem d13682 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 61 ∨ ¬ v 57 ∨ v 54 ∨ v 3 ∨ ¬ v 40 ∨ v 33 ∨ v 45 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b80 : ¬ v 80 := u5x3 h.g33.c6063 (neg2 b57) b3 b76 b45
  have b83 : v 83 := u5x3 h.g33.c6060 (neg2 b57) b3 b76 b45
  have b19 : v 19 := u4x0 h.g39.c7158 b33 b80 b47
  have b71 : v 71 := u4x1 h.g42.c7575 b6 (neg2 b83) b48
  have b15 : ¬ v 15 := u3x0 (d13240 v h) (neg2 b19) (neg2 b40)
  exact u5x5 h.g10.c1820 (neg2 b71) b15 b54 b61 (neg2 b66)

theorem d13683 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b78 : v 78 := u7x0 (d13678 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b5 : v 5 := u6x0 (d13679 v h) (neg2 b78) b29 b70 b6 b48
  have b35 : v 35 := u7x0 (d13666 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : v 40 := u5x0 (d10720 v h) (neg2 b78) b33 b29 b47
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b54 : ¬ v 54 := u4x0 h.g28.c4702 b29 (neg2 b78) b89
  have b57 : v 57 := u11x0 (d13680 v h) b89 b3 b33 (neg2 b78) (neg2 b66) b29 (neg2 b43) (neg2 b49) b42 b6
  have b90 : v 90 := u4x2 (d11718 v h) (neg2 b57) (neg2 b78) b29
  have b56 : v 56 := u4x2 h.g8.c1042 (neg2 b90) b6 b70
  have b64 : ¬ v 64 := u7x0 (d13681 v h) (neg2 b57) b54 b3 b45 b6 b48
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b76 : v 76 := u10x0 (d13682 v h) b61 (neg2 b57) b54 b3 (neg2 b40) b33 b45 b48 b47
  have b68 : v 68 := u6x0 (d12550 v h) (neg2 b76) (neg2 b49) b6 (neg2 b7) b48
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  exact u4x4 h.g41.c7512 (neg2 b68) b33 (neg2 b82) b47

theorem d13684 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b45 : ¬ v 45 := u7x0 (d13646 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b38 : v 38 := u7x0 (d13659 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b35 : v 35 := u7x0 (d13666 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b78 : v 78 := u7x0 (d13678 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b5 : v 5 := u6x0 (d13679 v h) (neg2 b78) b29 b70 b6 b48
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : v 40 := u5x0 (d10720 v h) (neg2 b78) b33 b29 b47
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b89 : v 89 := u7x0 (d13683 v h) b29 (neg2 b43) (neg2 b49) b42 b48 b47
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b71 : v 71 := u4x1 h.g42.c7575 b6 (neg2 b83) b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7584 b6 (neg2 b83) b48
  have b80 : ¬ v 80 := u4x3 h.g34.c6225 (neg2 b63) b45 b76
  have b19 : v 19 := u4x0 h.g39.c7157 b33 b80 (neg2 b89)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b15 : ¬ v 15 := u3x0 (d13240 v h) (neg2 b19) (neg2 b40)
  have b87 : v 87 := u4x3 h.g27.c4528 b15 (neg2 b71) b80
  have b91 : v 91 := u5x4 h.g30.c5026 (neg2 b66) b15 b29 (neg2 b78)
  have b56 : v 56 := u5x2 h.g7.c961 (neg2 b87) b3 b6 b70
  have b73 : v 73 := u4x1 h.g46.c8117 b21 b42 (neg2 b91)
  exact u4x4 h.g33.c6042 (neg2 b56) b45 (neg2 b73) b82

theorem d13685 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 45 ∨ ¬ v 89 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b34 : v 34 := u5x2 (d13568 v h) b33 b35 b48 b47
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b38 : v 38 := u4x3 h.g34.c6228 (neg2 b63) b45 b76
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b31 : ¬ v 31 := u3x0 (d13245 v h) (neg2 b38) (neg2 b29)
  exact u7x7 (d12856 v h) (neg2 b43) (neg2 b63) (neg2 b54) b31 (neg2 b38) b33 (neg2 b40)

theorem d13686 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 89 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b29 : v 29 := u6x0 (d13684 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b40 : ¬ v 40 := u9x0 (d13685 v h) b45 (neg2 b89) b35 (neg2 b29) (neg2 b43) b42 b48 b47
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b75 : ¬ v 75 := u5x2 h.g40.c7370 (neg2 b63) b47 b40 (neg2 b89)
  have b41 : v 41 := u4x2 h.g22.c3951 (neg2 b89) b40 b42
  have b68 : v 68 := u6x0 (d12550 v h) (neg2 b76) (neg2 b49) b6 (neg2 b7) b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7584 b6 (neg2 b76) b48
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b31 : v 31 := u4x2 h.g34.c6240 (neg2 b63) b45 b83
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  exact u4x4 h.g33.c6012 (neg2 b55) b38 b75 b45

theorem d13687 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b29 : v 29 := u6x0 (d13684 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b5 : v 5 := u4x1 h.g8.c1033 (neg2 b89) b6 b70
  have b45 : v 45 := u7x0 (d13686 v h) (neg2 b89) (neg2 b43) (neg2 b49) b42 b48 b47
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b85 : v 85 := u4x3 h.g33.c5812 b3 b31 b38
  have b87 : ¬ v 87 := u4x3 h.g33.c5813 b3 b31 b38
  have b21 : v 21 := u4x0 h.g46.c8134 b35 b42 b87
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b71 : ¬ v 71 := u4x1 h.g27.c4532 b15 (neg2 b78) (neg2 b85)
  have b63 : v 63 := u5x3 h.g11.c2215 (neg2 b85) b15 b19 b70
  have b59 : ¬ v 59 := u5x3 h.g11.c2218 (neg2 b85) b15 b19 b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b75 : ¬ v 75 := u4x2 h.g40.c7365 (neg2 b63) b47 b83
  have b52 : v 52 := u4x1 h.g19.c3576 b38 b59 b42
  exact u5x5 h.g28.c4631 (neg2 b52) b15 b75 (neg2 b78) (neg2 b85)

theorem d13688 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u6x0 (d13684 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b89 : ¬ v 89 := u7x0 (d13687 v h) (neg2 b78) (neg2 b43) (neg2 b49) b42 b48 b47
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b41 : v 41 := u5x0 (d12381 v h) b54 (neg2 b69) b48 b42
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b33 : v 33 := u5x0 (d13568 v h) b35 b34 b48 b47
  have b68 : ¬ v 68 := u5x1 (d12342 v h) b34 b55 b35 b48
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b61 : v 61 := u5x2 (d13608 v h) b40 (neg2 b69) b42 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b56 : v 56 := u10x1 (d13569 v h) b63 b83 b70 (neg2 b29) b42 b35 b34 b48 b47
  exact u8x8 (d13573 v h) (neg2 b43) b91 (neg2 b61) b75 (neg2 b69) (neg2 b56) b83 (neg2 b29)

theorem d13689 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 50 ∨ v 63 ∨ v 83 ∨ v 77 ∨ ¬ v 68 ∨ v 64 ∨ v 55 ∨ ¬ v 71 ∨ ¬ v 34 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 70 ∨ v 42 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b57 : ¬ v 57 := u4x1 (d11630 v h) b83 (neg2 b71) b90
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b15 : v 15 := u4x0 h.g10.c1738 b50 b57 b64
  have b33 : v 33 := u4x1 h.g41.c7509 (neg2 b68) b84 b47
  have b32 : v 32 := u5x1 h.g37.c7003 (neg2 b68) b77 b84 b91
  have b20 : ¬ v 20 := u4x2 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b34)
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  have b18 : ¬ v 18 := u4x2 h.g2.c255 (neg2 b15) (neg2 b29) (neg2 b32)
  exact u4x4 h.g10.c1818 b18 b19 b20 b21

theorem d13690 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u6x0 (d13684 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b78 : ¬ v 78 := u6x0 (d13688 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b69 : ¬ v 69 := u5x2 (d12381 v h) b41 b54 b48 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b50 : ¬ v 50 := u4x1 (d11731 v h) (neg2 b71) b89 b82
  have b56 : v 56 := u17x0 (d13689 v h) b50 b63 b83 b77 (neg2 b68) b64 b55 (neg2 b71) (neg2 b34) (neg2 b29) (neg2 b43) (neg2 b49) b70 b42 b6 b47
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b40 : v 40 := u4x1 h.g21.c3762 (neg2 b75) b41 b42
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b61 : ¬ v 61 := u5x3 h.g17.c3325 (neg2 b84) b35 b33 b69
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b22 : ¬ v 22 := u6x0 (d13561 v h) (neg2 b90) b70 (neg2 b29) (neg2 b40) (neg2 b34)
  have b67 : ¬ v 67 := u5x4 h.g12.c2468 (neg2 b71) b22 b54 b61
  have b53 : ¬ v 53 := u5x0 h.g28.c4663 b22 (neg2 b71) b82 b89
  have b46 : v 46 := u4x0 h.g24.c4111 b47 b48 b67
  have b39 : v 39 := u4x0 h.g20.c3609 b53 b41 b42
  exact u3x3 (d13260 v h) (neg2 b46) (neg2 b39) (neg2 b43)

theorem d13691 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b29 : v 29 := u6x0 (d13684 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b78 : ¬ v 78 := u6x0 (d13688 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b89 : v 89 := u6x0 (d13690 v h) (neg2 b43) (neg2 b49) b42 b48 b47
  have b45 : v 45 := u7x0 (d13686 v h) (neg2 b89) (neg2 b43) (neg2 b49) b42 b48 b47
  have b63 : v 63 := u5x0 (d13384 v h) (neg2 b89) b41 b70 (neg2 b29)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b82 : ¬ v 82 := u4x3 h.g40.c7359 (neg2 b63) b47 b76
  have b52 : v 52 := u4x1 h.g19.c3582 b38 b41 b42
  have b85 : v 85 := u4x3 h.g33.c5812 b3 b31 b38
  have b87 : ¬ v 87 := u4x3 h.g33.c5813 b3 b31 b38
  have b15 : v 15 := u5x1 h.g28.c4637 (neg2 b52) (neg2 b71) b82 (neg2 b85)
  have b21 : v 21 := u4x0 h.g46.c8134 b35 b42 b87
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d13692 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 63 ∨ ¬ v 29 ∨ v 43 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b78 : ¬ v 78 := u4x3 h.g30.c4929 (neg2 b63) b43 b76
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b55 : v 55 := u4x2 h.g7.c854 (neg2 b83) b6 (neg2 b64)
  have b77 : v 77 := u5x2 h.g44.c7872 (neg2 b64) b6 (neg2 b83) b48
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  exact u5x5 h.g21.c3806 (neg2 b77) b42 (neg2 b55) b41 (neg2 b69)

theorem d13693 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 64 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u4x2 h.g42.c7587 b6 (neg2 b76) b48
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b84 : v 84 := u5x3 h.g44.c7878 (neg2 b64) b6 (neg2 b76) b48
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  exact u4x4 h.g17.c3321 (neg2 b84) b35 (neg2 b54) b34

theorem d13694 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 89 ∨ ¬ v 29 ∨ v 43 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b76 : ¬ v 76 := u6x0 (d13693 v h) b35 (neg2 b29) (neg2 b64) b6 b48
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b63 : ¬ v 63 := u7x1 (d13692 v h) b76 (neg2 b29) b43 b42 b48 b47
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  exact u4x4 h.g18.c3459 (neg2 b89) b33 b63 b35

theorem d13695 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 29 ∨ v 43 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b35 : v 35 := u7x0 (d13694 v h) (neg2 b89) (neg2 b29) b43 b42 b48 b47
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b76 : v 76 := u7x0 (d13692 v h) (neg2 b63) (neg2 b29) b43 b42 b48 b47
  exact u4x4 h.g42.c7584 b6 (neg2 b76) (neg2 b83) b48

theorem d13697 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 29 ∨ ¬ v 64 ∨ ¬ v 49 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b68 : v 68 := u6x0 (d12550 v h) (neg2 b76) (neg2 b49) b6 (neg2 b7) b48
  have b41 : v 41 := u4x2 h.g42.c7587 b6 (neg2 b76) b48
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b35 : v 35 := u6x1 (d13693 v h) (neg2 b76) (neg2 b29) (neg2 b64) b6 b48
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 h.g17.c3266 (neg2 b82) b33 (neg2 b54) b34 (neg2 b68)

theorem d13698 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 33 ∨ v 43 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b77 : v 77 := u4x1 (d11592 v h) (neg2 b64) b43 (neg2 b78)
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  exact u4x4 h.g21.c3801 (neg2 b77) b42 (neg2 b55) b61

theorem d13699 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b43 : ¬ v 43 := u5x0 (d13691 v h) (neg2 b49) b42 b48 b47
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b76 : ¬ v 76 := u6x0 (d13697 v h) (neg2 b29) (neg2 b64) (neg2 b49) b6 b48
  have b89 : ¬ v 89 := u6x0 (d13695 v h) (neg2 b29) b43 b42 b48 b47
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : v 34 := u6x0 (d13698 v h) b33 b43 b42 b48 b47
  have b41 : ¬ v 41 := u3x0 (d13238 v h) (neg2 b34) (neg2 b29)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b77 : v 77 := u5x2 h.g44.c7875 (neg2 b64) b6 b41 b48
  have b68 : v 68 := u5x4 h.g24.c4138 (neg2 b71) b43 b47 b48
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b55 : ¬ v 55 := u4x0 h.g47.c8314 b42 (neg2 b77) b89
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b83 : ¬ v 83 := u4x0 h.g7.c854 b6 b55 (neg2 b64)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b57 : ¬ v 57 := u4x0 (d11639 v h) b76 b83 b43
  have b53 : v 53 := u4x1 h.g20.c3609 b39 b41 b42
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b22 : ¬ v 22 := u7x4 (d9959 v h) b42 (neg2 b54) (neg2 b77) b89 (neg2 b53) (neg2 b29)
  exact u4x4 h.g12.c2396 b22 (neg2 b53) b57 (neg2 b67)

theorem d13700 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : ¬ v 43 := u5x0 (d13691 v h) (neg2 b49) b42 b48 b47
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b89 : ¬ v 89 := u6x0 (d13695 v h) (neg2 b29) b43 b42 b48 b47
  have b35 : ¬ v 35 := u6x0 (d13699 v h) (neg2 b29) (neg2 b49) b42 b48 b47
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b78 : ¬ v 78 := u4x0 (d11675 v h) (neg2 b64) b55 b6
  have b71 : ¬ v 71 := u4x0 (d11611 v h) b54 (neg2 b64) b6
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d13701 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b43 : ¬ v 43 := u5x0 (d13691 v h) (neg2 b49) b42 b48 b47
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b29 : ¬ v 29 := u5x0 (d13700 v h) (neg2 b49) b42 b48 b47
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b68 : v 68 := u5x4 h.g24.c4138 (neg2 b71) b43 b47 b48
  have b50 : ¬ v 50 := u4x2 (d11729 v h) (neg2 b71) (neg2 b64) b6
  have b57 : v 57 := u4x2 h.g15.c3035 b29 b50 (neg2 b68)
  have b61 : ¬ v 61 := u4x2 h.g15.c3038 b29 b50 (neg2 b68)
  have b83 : v 83 := u4x2 (d11639 v h) (neg2 b57) b76 b43
  have b55 : v 55 := u4x2 h.g7.c854 (neg2 b83) b6 (neg2 b64)
  have b77 : v 77 := u5x2 h.g44.c7872 (neg2 b64) b6 (neg2 b83) b48
  exact u4x4 h.g21.c3801 (neg2 b77) b42 (neg2 b55) b61

theorem d13702 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b70 : ¬ v 70 := u4x0 (d13631 v h) b42 b48 b47
  have b49 : ¬ v 49 := u4x0 (d13701 v h) b42 b48 b47
  have b77 : ¬ v 77 := u4x0 h.g25.c4302 b49 b47 b48
  have b43 : v 43 := u4x0 h.g23.c4032 b47 b48 b49
  have b83 : ¬ v 83 := u4x0 h.g26.c4464 b48 b47 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4491 b49 b47 b48
  have b44 : v 44 := u4x0 h.g23.c4059 b47 b48 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4437 b47 b48 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b46 : v 46 := u4x0 h.g24.c4113 b47 b48 b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4248 b47 b48 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b64 : ¬ v 64 := u5x0 h.g44.c7869 b6 b77 b84 b48
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b50 : ¬ v 50 := u5x0 h.g43.c7680 b6 b75 b82 b48
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b88 : ¬ v 88 := u5x0 h.g22.c3898 b39 b56 b63 b70
  have b57 : ¬ v 57 := u4x0 (d11637 v h) b76 b83 b90
  have b29 : v 29 := u4x0 h.g15.c3034 b50 b57 b64
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b23 : ¬ v 23 := u4x2 h.g3.c358 (neg2 b22) (neg2 b43) (neg2 b44)
  exact u4x4 h.g32.c5218 b23 b30 b37 b88

theorem d13703 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : v 42 := u3x0 (d13702 v h) b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b77 : ¬ v 77 := u4x0 h.g25.c4302 b49 b47 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4464 b48 b47 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4491 b49 b47 b48
  have b44 : v 44 := u4x0 h.g23.c4059 b47 b48 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4437 b47 b48 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b46 : v 46 := u4x0 h.g24.c4113 b47 b48 b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4248 b47 b48 b49
  have b70 : ¬ v 70 := u4x3 (d10375 v h) b47 b49 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b64 : ¬ v 64 := u5x0 h.g44.c7869 b6 b77 b84 b48
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b50 : ¬ v 50 := u5x0 h.g43.c7680 b6 b75 b82 b48
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b88 : ¬ v 88 := u5x0 h.g22.c3898 b39 b56 b63 b70
  have b57 : ¬ v 57 := u4x0 (d11637 v h) b76 b83 b90
  have b29 : v 29 := u4x0 h.g15.c3034 b50 b57 b64
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b23 : ¬ v 23 := u4x2 h.g3.c358 (neg2 b22) (neg2 b43) (neg2 b44)
  exact u4x4 h.g32.c5218 b23 b30 b37 b88

theorem d13704 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : v 42 := u3x0 (d13702 v h) b48 b47
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b43 : ¬ v 43 := u3x0 (d13703 v h) b48 b47
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b49 : v 49 := u4x3 h.g23.c4032 b43 b47 b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b76 : ¬ v 76 := u6x0 (d13697 v h) (neg2 b29) (neg2 b64) (neg2 b49) b6 b48
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b71 : ¬ v 71 := u6x3 (d10987 v h) (neg2 b64) b62 b35 b43 b6
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b69 : v 69 := u5x4 h.g25.c4327 (neg2 b78) b43 b47 b48
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b37 : v 37 := u4x1 h.g32.c5362 (neg2 b55) b75 b89
  have b56 : ¬ v 56 := u4x0 h.g28.c4740 b43 b75 (neg2 b78)
  have b39 : v 39 := u4x1 h.g36.c6658 (neg2 b55) b75 b89
  have b38 : v 38 := u4x1 h.g33.c6010 (neg2 b55) b75 b89
  have b2 : ¬ v 2 := u4x0 h.g0.c95 (neg2 b37) (neg2 b7) (neg2 b42)
  have b30 : ¬ v 30 := u3x0 (d13249 v h) (neg2 b37) (neg2 b29)
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b32 : ¬ v 32 := u3x0 (d13230 v h) (neg2 b39) (neg2 b29)
  have b31 : ¬ v 31 := u3x0 (d13245 v h) (neg2 b38) (neg2 b29)
  have b79 : ¬ v 79 := u5x3 h.g32.c5620 (neg2 b64) b2 b30 b91
  have b13 : v 13 := u4x0 h.g42.c7617 b34 b79 b48
  exact u7x7 (d12814 v h) (neg2 b13) b79 (neg2 b41) b32 b31 (neg2 b39) (neg2 b38)

theorem d13705 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : ¬ v 6 := u3x0 (d13625 v h) b48 b47
  have b42 : v 42 := u3x0 (d13702 v h) b48 b47
  have b43 : ¬ v 43 := u3x0 (d13703 v h) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b29 : ¬ v 29 := u3x0 (d13704 v h) b48 b47
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b68 : v 68 := u5x4 h.g24.c4138 (neg2 b71) b43 b47 b48
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b33 : v 33 := u4x1 h.g41.c7515 (neg2 b68) b40 b47
  have b35 : v 35 := u4x1 h.g47.c8293 (neg2 b54) (neg2 b84) b89
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d13706 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 42 ∨ ¬ v 64 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b55 : v 55 := u4x2 h.g7.c854 (neg2 b83) b6 (neg2 b64)
  have b50 : ¬ v 50 := u4x2 h.g7.c863 (neg2 b83) b6 (neg2 b64)
  have b5 : v 5 := u4x2 h.g7.c872 (neg2 b83) b6 (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b49 : v 49 := u5x1 (d10313 v h) (neg2 b84) (neg2 b77) b35 (neg2 b70)
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b71 : ¬ v 71 := u5x0 h.g24.c4133 b43 b47 b61 (neg2 b70)
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b90 : ¬ v 90 := u4x3 h.g44.c7820 (neg2 b55) b41 b75
  have b85 : v 85 := u4x3 h.g42.c7570 b6 b71 b78
  have b56 : v 56 := u5x2 h.g17.c3333 (neg2 b85) b29 b63 b35
  have b54 : ¬ v 54 := u6x0 (d11335 v h) b29 b47 (neg2 b85) b35 (neg2 b70)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b76 : ¬ v 76 := u4x0 h.g5.c665 b6 b54 (neg2 b64)
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  exact u5x5 h.g40.c7330 (neg2 b62) b40 b76 (neg2 b82) b90

theorem d13707 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 42 ∨ ¬ v 64 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b29 : v 29 := u6x0 (d13706 v h) (neg2 b42) (neg2 b64) b43 b6 b47
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b83 : v 83 := u4x2 (d11639 v h) (neg2 b57) b76 b43
  have b78 : ¬ v 78 := u4x2 (d11638 v h) (neg2 b57) b76 b43
  have b5 : v 5 := u4x2 h.g7.c872 (neg2 b83) b6 (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b71 : ¬ v 71 := u6x3 (d10987 v h) (neg2 b64) b62 b35 b43 b6
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b85 : v 85 := u4x3 h.g42.c7570 b6 b71 b78
  have b56 : ¬ v 56 := u5x0 h.g28.c4736 b43 b75 b82 (neg2 b85)
  exact u4x4 (d11561 v h) (neg2 b64) b63 (neg2 b85) b56

theorem d13708 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 64 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b29 : v 29 := u6x0 (d13706 v h) (neg2 b42) (neg2 b64) b43 b6 b47
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b76 : v 76 := u6x0 (d13707 v h) (neg2 b42) (neg2 b64) b43 b6 b47
  have b5 : v 5 := u4x2 h.g5.c683 (neg2 b76) b6 (neg2 b64)
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b91 : ¬ v 91 := u4x0 h.g19.c3504 b35 (neg2 b54) b63
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b41 : v 41 := u5x3 h.g44.c7882 (neg2 b64) b6 (neg2 b76) b91
  have b84 : v 84 := u5x3 h.g44.c7876 (neg2 b64) b6 (neg2 b76) b91
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  exact u5x5 (d10313 v h) (neg2 b84) b49 (neg2 b77) b35 (neg2 b70)

theorem d13709 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 76 ∨ v 42 ∨ ¬ v 64 ∨ ¬ v 57 ∨ v 63 ∨ v 43 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  have b33 : v 33 := u4x1 h.g18.c3459 (neg2 b89) b63 b35
  have b40 : v 40 := u4x1 h.g22.c3945 (neg2 b89) b63 b42
  have b83 : ¬ v 83 := u5x3 h.g44.c7879 (neg2 b64) b6 (neg2 b76) b91
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  exact u4x4 (d11543 v h) b83 (neg2 b57) b29 b43

theorem d13710 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 76 ∨ ¬ v 64 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : v 5 := u4x2 h.g5.c683 (neg2 b76) b6 (neg2 b64)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b42 : ¬ v 42 := u5x0 (d13708 v h) (neg2 b64) b43 b6 b47
  have b35 : v 35 := u8x0 (d13709 v h) (neg2 b76) b42 (neg2 b64) (neg2 b57) b63 b43 b6
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b29 : v 29 := u4x1 h.g28.c4701 (neg2 b54) b82 b43
  have b40 : v 40 := u4x3 h.g42.c7569 (neg2 b70) b47 b33
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b90 : ¬ v 90 := u5x4 h.g43.c7796 (neg2 b54) b34 (neg2 b76) b82
  have b83 : ¬ v 83 := u5x3 h.g44.c7879 (neg2 b64) b6 (neg2 b76) b91
  have b71 : ¬ v 71 := u4x2 (d11632 v h) b83 (neg2 b57) b43
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g28.c4737 b43 b75 b82
  have b85 : ¬ v 85 := u4x2 (d11560 v h) (neg2 b64) b56 b6
  have b32 : ¬ v 32 := u6x1 (d13435 v h) b85 (neg2 b7) b71 (neg2 b35) (neg2 b29)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b46 : v 46 := u5x4 h.g35.c6627 (neg2 b54) b32 b75 b82
  have b4 : v 4 := u5x1 h.g36.c6724 (neg2 b57) b32 b83 b90
  have b77 : v 77 := u5x2 h.g31.c5116 (neg2 b70) b43 (neg2 b78) b91
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  exact u4x4 h.g47.c8316 (neg2 b55) b42 (neg2 b77) b49

theorem d13711 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 64 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : ¬ v 42 := u5x0 (d13708 v h) (neg2 b64) b43 b6 b47
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b5 : v 5 := u4x2 h.g5.c683 (neg2 b76) b6 (neg2 b64)
  have b35 : v 35 := u8x0 (d13709 v h) (neg2 b76) b42 (neg2 b64) (neg2 b57) b63 b43 b6
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b91 : v 91 := u6x0 (d13710 v h) (neg2 b76) (neg2 b64) b43 b6 b47
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b55 : ¬ v 55 := u4x2 h.g22.c3990 (neg2 b91) b42 b63
  have b75 : v 75 := u4x2 h.g28.c4737 (neg2 b56) b43 b82
  have b83 : ¬ v 83 := u4x0 h.g7.c854 b6 b55 (neg2 b64)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  exact u5x5 h.g40.c7311 (neg2 b61) b33 (neg2 b75) b83 b47

theorem d13712 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b42 : ¬ v 42 := u5x0 (d13708 v h) (neg2 b64) b43 b6 b47
  have b76 : ¬ v 76 := u5x0 (d13711 v h) (neg2 b64) b43 b6 b47
  have b83 : v 83 := u4x2 (d11639 v h) (neg2 b57) b76 b43
  have b55 : v 55 := u4x2 h.g7.c854 (neg2 b83) b6 (neg2 b64)
  have b40 : v 40 := u5x1 (d12766 v h) b47 (neg2 b70) (neg2 b55) b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3990 b42 (neg2 b55) b63
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  exact u5x5 h.g44.c7888 (neg2 b64) b6 b34 (neg2 b83) b91

theorem d13715 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 49 ∨ ¬ v 29 ∨ ¬ v 35 ∨ v 76 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  exact u5x5 h.g36.c6714 (neg2 b57) b4 b76 b39 b46

theorem d13716 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 32 ∨ ¬ v 41 ∨ ¬ v 5 ∨ ¬ v 40 ∨ v 78 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  exact u4x4 h.g35.c6456 b4 b32 b78 b46

theorem d13717 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 35 ∨ v 62 ∨ ¬ v 40 ∨ v 91 ∨ v 78 ∨ ¬ v 83 ∨ v 76 ∨ v 64 ∨ ¬ v 57 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : v 5 := u4x0 h.g38.c7104 b33 b78 b47
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b69 : v 69 := u5x4 h.g17.c3295 (neg2 b83) b34 b33 b62
  have b49 : v 49 := u5x1 h.g26.c4484 (neg2 b84) b47 b62 (neg2 b70)
  have b41 : v 41 := u5x1 h.g45.c8023 (neg2 b69) b34 (neg2 b83) b91
  have b32 : ¬ v 32 := u6x0 (d13715 v h) (neg2 b49) (neg2 b29) (neg2 b35) b76 (neg2 b57)
  have b39 : ¬ v 39 := u7x0 (d13716 v h) b32 (neg2 b41) (neg2 b5) (neg2 b40) b78 (neg2 b48)
  exact u4x4 h.g38.c7054 (neg2 b69) b39 b32 b91

theorem d13718 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 68 ∨ v 78 ∨ ¬ v 57 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u4x1 (d11634 v h) (neg2 b57) b68 b5
  exact u4x4 h.g38.c7086 b5 b71 b78 b47

theorem d13719 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 62 ∨ ¬ v 40 ∨ v 91 ∨ v 78 ∨ ¬ v 83 ∨ v 76 ∨ v 64 ∨ ¬ v 57 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b5 : v 5 := u5x0 (d13718 v h) b68 b78 (neg2 b57) b47
  have b33 : v 33 := u11x0 (d13717 v h) (neg2 b35) b62 (neg2 b40) b91 b78 (neg2 b83) b76 b64 (neg2 b57) b47
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d13720 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 91 ∨ v 76 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b78 : ¬ v 78 := u4x2 (d11638 v h) (neg2 b57) b76 b43
  have b83 : v 83 := u4x2 (d11639 v h) (neg2 b57) b76 b43
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b90 : ¬ v 90 := u4x3 h.g42.c7592 b6 b34 (neg2 b83)
  have b85 : v 85 := u4x3 h.g42.c7591 b6 b34 (neg2 b83)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b35 : ¬ v 35 := u10x0 (d13719 v h) b62 (neg2 b40) b91 b78 (neg2 b83) b76 b64 (neg2 b57) b47
  have b33 : v 33 := u4x2 h.g17.c3303 (neg2 b83) b34 b35
  have b29 : v 29 := u8x2 (d11443 v h) b35 b42 b47 b90 (neg2 b85) b34 (neg2 b70)
  exact u3x3 (d13237 v h) (neg2 b33) (neg2 b40) (neg2 b29)

theorem d13721 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 76 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b83 : v 83 := u4x2 (d11639 v h) (neg2 b57) b76 b43
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b55 : ¬ v 55 := u5x3 (d12766 v h) b47 b40 (neg2 b70) b42
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b5 : v 5 := u5x1 h.g39.c7200 (neg2 b57) b76 b40 b47
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b41 : v 41 := u4x3 h.g21.c3816 (neg2 b77) b42 b40
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b34 : v 34 := u4x1 h.g17.c3285 (neg2 b83) b55 b35
  have b50 : ¬ v 50 := u5x0 h.g43.c7681 b6 b75 (neg2 b83) b89
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  exact u3x3 (d13238 v h) (neg2 b41) (neg2 b34) (neg2 b29)

theorem d13722 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b83 : v 83 := u4x2 (d11639 v h) (neg2 b57) b76 b43
  have b78 : ¬ v 78 := u4x2 (d11638 v h) (neg2 b57) b76 b43
  have b40 : v 40 := u6x0 (d13721 v h) b76 b42 b43 b6 b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b91 : v 91 := u7x1 (d13720 v h) (neg2 b40) b76 b42 b43 b6 b47
  have b85 : v 85 := u4x3 h.g42.c7591 b6 b34 (neg2 b83)
  have b62 : ¬ v 62 := u4x0 h.g48.c8495 b42 b76 (neg2 b91)
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b55 : ¬ v 55 := u4x2 h.g22.c3990 (neg2 b91) b42 b63
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b29 : v 29 := u4x2 h.g28.c4755 (neg2 b56) b43 b82
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b68 : ¬ v 68 := u5x4 h.g17.c3278 (neg2 b83) b34 b55 b62
  have b5 : v 5 := u6x2 (d11352 v h) b78 (neg2 b29) b47 (neg2 b85) (neg2 b40)
  have b84 : v 84 := u4x3 h.g42.c7554 (neg2 b70) b47 (neg2 b75)
  have b49 : v 49 := u5x1 h.g26.c4484 (neg2 b84) b47 b62 (neg2 b70)
  have b14 : v 14 := u4x1 h.g9.c1524 (neg2 b84) b55 b62
  have b13 : ¬ v 13 := u4x0 h.g2.c231 (neg2 b48) (neg2 b14) (neg2 b49)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  exact u4x4 h.g9.c1303 (neg2 b75) b12 b13 b68

theorem d13723 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 84 ∨ ¬ v 5 ∨ v 68 ∨ v 55 ∨ ¬ v 76 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : v 49 := u5x1 h.g26.c4484 (neg2 b84) b47 b62 (neg2 b70)
  have b14 : v 14 := u4x1 h.g9.c1524 (neg2 b84) b55 b62
  have b13 : ¬ v 13 := u4x0 h.g2.c231 (neg2 b48) (neg2 b14) (neg2 b49)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  exact u4x4 h.g9.c1330 (neg2 b76) b13 b12 b68

theorem d13724 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 5 ∨ v 68 ∨ ¬ v 83 ∨ v 55 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  have b14 : v 14 := u4x3 h.g9.c1503 (neg2 b83) b13 b55
  exact u4x4 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7) (neg2 b14)

theorem d13725 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 37 ∨ ¬ v 61 ∨ v 82 ∨ ¬ v 29 ∨ v 90 ∨ ¬ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  have b46 : v 46 := u4x1 h.g36.c6699 (neg2 b56) b32 b82
  exact u6x6 (d12853 v h) (neg2 b37) (neg2 b46) (neg2 b39) b82 (neg2 b56) (neg2 b29)

theorem d13726 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 62 ∨ ¬ v 61 ∨ v 71 ∨ ¬ v 84 ∨ v 82 ∨ ¬ v 29 ∨ ¬ v 35 ∨ v 90 ∨ ¬ v 56 ∨ ¬ v 91 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b14 : ¬ v 14 := u4x2 h.g2.c231 (neg2 b13) (neg2 b48) (neg2 b49)
  have b72 : v 72 := u4x1 h.g46.c8087 b14 (neg2 b84) (neg2 b91)
  have b37 : v 37 := u4x1 h.g32.c5560 (neg2 b62) (neg2 b72) b90
  have b32 : v 32 := u7x0 (d13725 v h) (neg2 b37) (neg2 b61) b82 (neg2 b29) b90 (neg2 b56)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d13727 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 37 ∨ ¬ v 44 ∨ v 78 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : ¬ v 31 := u3x0 (d13245 v h) (neg2 b38) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b45 : ¬ v 45 := u4x3 h.g4.c427 (neg2 b37) (neg2 b44) (neg2 b38)
  exact u4x4 h.g33.c5808 b3 b31 b78 b45

theorem d13728 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 78 ∨ v 49 ∨ v 77 ∨ ¬ v 61 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 69 ∨ v 90 ∨ ¬ v 83 ∨ v 55 ∨ ¬ v 40 ∨ ¬ v 91 ∨ ¬ v 76 ∨ v 63 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b68 : ¬ v 68 := u4x3 h.g17.c3284 (neg2 b83) b34 b55
  have b13 : v 13 := u6x0 (d13724 v h) (neg2 b5) b68 (neg2 b83) b55 (neg2 b76)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x3 h.g17.c3285 (neg2 b83) b34 b55
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b62 : v 62 := u7x0 (d13723 v h) (neg2 b84) (neg2 b5) b68 b55 (neg2 b76) b47
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b88 : ¬ v 88 := u4x3 h.g38.c7037 (neg2 b69) b39 b77
  have b74 : ¬ v 74 := u4x2 h.g37.c6856 (neg2 b62) b39 b90
  have b46 : v 46 := u4x1 h.g38.c7065 (neg2 b70) b77 b39
  have b27 : v 27 := u4x0 h.g43.c7663 (neg2 b76) (neg2 b83) b88
  have b28 : v 28 := u4x0 h.g46.c8142 b74 (neg2 b84) b49
  have b81 : v 81 := u6x2 (d9854 v h) b74 (neg2 b5) b47 b49 (neg2 b7)
  have b11 : ¬ v 11 := u4x0 h.g2.c227 (neg2 b46) (neg2 b13) (neg2 b48)
  have b14 : ¬ v 14 := u4x2 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b28)
  have b58 : ¬ v 58 := u5x3 h.g9.c1446 (neg2 b81) b11 b55 b14
  have b72 : v 72 := u4x1 h.g46.c8087 b14 (neg2 b84) (neg2 b91)
  have b51 : ¬ v 51 := u4x2 h.g10.c1722 (neg2 b91) b14 b63
  have b44 : v 44 := u4x0 h.g23.c4034 b51 b58 (neg2 b70)
  have b37 : v 37 := u4x1 h.g32.c5560 (neg2 b62) (neg2 b72) b90
  have b38 : ¬ v 38 := u7x0 (d13727 v h) (neg2 b37) (neg2 b44) b78 (neg2 b29) (neg2 b5) (neg2 b40)
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b31 : v 31 := u4x1 h.g34.c6190 (neg2 b61) b38 b90
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d13729 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 49 ∨ v 77 ∨ ¬ v 61 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 69 ∨ v 90 ∨ ¬ v 83 ∨ v 55 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 91 ∨ ¬ v 76 ∨ v 63 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b68 : ¬ v 68 := u4x3 h.g17.c3284 (neg2 b83) b34 b55
  have b13 : v 13 := u6x0 (d13724 v h) (neg2 b5) b68 (neg2 b83) b55 (neg2 b76)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x3 h.g17.c3285 (neg2 b83) b34 b55
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b62 : v 62 := u7x0 (d13723 v h) (neg2 b84) (neg2 b5) b68 b55 (neg2 b76) b47
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b32 : ¬ v 32 := u16x0 (d13728 v h) b78 b49 b77 (neg2 b61) (neg2 b29) (neg2 b5) (neg2 b69) b90 (neg2 b83) b55 (neg2 b40) (neg2 b91) (neg2 b76) b63 b47
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  have b46 : v 46 := u4x1 h.g36.c6699 (neg2 b56) b32 b82
  have b37 : ¬ v 37 := u7x1 (d13725 v h) b32 (neg2 b61) b82 (neg2 b29) b90 (neg2 b56)
  have b86 : ¬ v 86 := u4x3 h.g32.c5741 (neg2 b69) b37 b77
  have b72 : ¬ v 72 := u4x2 h.g32.c5560 (neg2 b62) b37 b90
  have b38 : v 38 := u7x0 (d12990 v h) b86 b72 (neg2 b13) b77 (neg2 b48) (neg2 b70)
  have b31 : ¬ v 31 := u3x0 (d13245 v h) (neg2 b38) (neg2 b29)
  have b45 : ¬ v 45 := u4x1 h.g4.c432 (neg2 b38) (neg2 b39) (neg2 b46)
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  exact u4x4 h.g33.c5808 b3 b31 b78 b45

theorem d13730 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 91 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d13705 v h) b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b40 : v 40 := u4x2 h.g22.c3999 (neg2 b91) b42 b63
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b55 : ¬ v 55 := u4x2 h.g22.c3990 (neg2 b91) b42 b63
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b76 : v 76 := u5x0 (d13722 v h) b42 b43 b6 b47
  have b64 : ¬ v 64 := u4x0 (d13712 v h) b43 b6 b47
  have b90 : ¬ v 90 := u4x3 h.g42.c7583 b6 (neg2 b76) (neg2 b83)
  have b85 : v 85 := u4x3 h.g42.c7582 b6 (neg2 b76) (neg2 b83)
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b35 : v 35 := u4x3 h.g17.c3285 (neg2 b83) b34 b55
  have b68 : ¬ v 68 := u4x3 h.g17.c3284 (neg2 b83) b34 b55
  have b5 : v 5 := u4x2 h.g5.c682 (neg2 b76) b6 b68
  have b50 : ¬ v 50 := u4x2 h.g5.c673 (neg2 b76) b6 b68
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b29 : v 29 := u4x0 h.g15.c3040 b50 b34 b64
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b71 : ¬ v 71 := u7x1 (d11407 v h) (neg2 b56) b90 (neg2 b85) b43 b33 (neg2 b70)
  have b75 : v 75 := u4x2 h.g28.c4737 (neg2 b56) b43 b82
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b62 : v 62 := u7x0 (d13723 v h) (neg2 b84) (neg2 b5) b68 b55 (neg2 b76) b47
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b13 : v 13 := u6x0 (d13724 v h) (neg2 b5) b68 (neg2 b83) b55 (neg2 b76)
  have b49 : ¬ v 49 := u13x0 (d13726 v h) (neg2 b13) (neg2 b62) (neg2 b61) b71 (neg2 b84) b82 (neg2 b29) (neg2 b35) b90 (neg2 b56) (neg2 b91) (neg2 b48)
  have b78 : v 78 := u16x0 (d13729 v h) b49 b77 (neg2 b61) (neg2 b29) (neg2 b5) (neg2 b69) b90 (neg2 b83) b55 (neg2 b40) (neg2 b56) (neg2 b91) (neg2 b76) b63 b47
  exact u4x4 h.g31.c5118 (neg2 b70) b43 b77 (neg2 b78)

end Cached8101.SevenCore
