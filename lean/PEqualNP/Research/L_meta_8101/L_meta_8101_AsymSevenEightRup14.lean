import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup13

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9043 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x2 h.g7.c618 (neg2 b68) (neg2 b80)
  have b26 : v 26 := u3x2 h.g8.c756 (neg2 b136) (neg2 b80)
  exact u4x4 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25) (neg2 b26)

theorem d9049 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 27 ∨ ¬ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b170 : v 170 := u3x2 (d8475 v h) (neg2 b207) b27
  exact u3x3 h.g10.c886 (neg2 b170) (neg2 b74) b27

theorem d9050 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 20 ∨ ¬ v 100 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b209 : v 209 := u3x1 (d4959 v h) (neg2 b173) b20
  exact u3x3 h.g12.c1053 (neg2 b209) (neg2 b100) b20

theorem d9051 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 := by
  apply Classical.byContradiction
  intro rejected
  have b139 : v 139 := Classical.byContradiction (fun z => rejected z)
  have b170 : ¬ v 170 := u2x1 h.g41.c3734 (neg2 b139)
  exact u2x2 (d4803 v h) (neg2 b139) b170

theorem d9056 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b67 : v 67 := u2x1 (d8703 v h) (neg2 b135)
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  exact u3x3 h.g10.c884 (neg2 b170) (neg2 b57) b5

theorem d9059 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b170 : v 170 := u2x1 (d4977 v h) (neg2 b240)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b18 : v 18 := u2x1 (d4961 v h) (neg2 b170)
  have b75 : v 75 := u2x1 h.g13.c1151 (neg2 b240)
  exact u4x4 (d5019 v h) (neg2 b135) (neg2 b18) (neg2 b75) (neg2 b17)

theorem d9063 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b67 : v 67 := u2x1 (d8703 v h) (neg2 b135)
  have b72 : v 72 := u2x1 h.g8.c737 (neg2 b135)
  exact u3x3 h.g7.c608 (neg2 b67) (neg2 b72) b3

theorem d9064 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected z)
  have b170 : v 170 := u2x1 (d4977 v h) (neg2 b240)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b67 : v 67 := u2x1 (d8703 v h) (neg2 b135)
  have b17 : ¬ v 17 := u2x1 (d9059 v h) (neg2 b240)
  have b73 : v 73 := u2x1 h.g10.c875 (neg2 b170)
  exact u3x3 h.g7.c609 (neg2 b67) (neg2 b73) b17

theorem d9069 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr z)
  have b170 : v 170 := u2x1 (d8510 v h) (neg2 b205)
  have b74 : v 74 := u2x1 h.g11.c1013 (neg2 b205)
  exact u3x3 h.g10.c886 (neg2 b170) (neg2 b74) b27

theorem d9070 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : v 5 := u2x1 (d9056 v h) (neg2 b170)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b3 : v 3 := u2x1 (d9063 v h) (neg2 b135)
  have b6 : v 6 := u2x1 (d5400 v h) (neg2 b170)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d9071 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b170 : v 170 := u2x1 (d8510 v h) (neg2 b205)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b67 : v 67 := u2x1 (d8703 v h) (neg2 b135)
  have b74 : v 74 := u2x1 h.g11.c1013 (neg2 b205)
  exact u3x3 h.g7.c610 (neg2 b67) (neg2 b74) b25

theorem d9072 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b67 : v 67 := u2x1 (d8703 v h) (neg2 b135)
  have b73 : v 73 := u2x1 h.g10.c875 (neg2 b170)
  exact u3x3 h.g7.c609 (neg2 b67) (neg2 b73) b17

theorem d9074 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 := by
  apply Classical.byContradiction
  intro rejected
  have b205 : v 205 := Classical.byContradiction (fun z => rejected z)
  have b25 : v 25 := u2x1 (d9071 v h) (neg2 b205)
  have b170 : v 170 := u2x1 (d8510 v h) (neg2 b205)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b3 : v 3 := u2x1 (d9063 v h) (neg2 b135)
  have b6 : v 6 := u2x1 (d5400 v h) (neg2 b170)
  have b27 : v 27 := u2x1 (d9069 v h) (neg2 b205)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d9076 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected z)
  have b173 : ¬ v 173 := u2x1 h.g40.c3617 (neg2 b71)
  have b172 : ¬ v 172 := u2x1 h.g40.c3616 (neg2 b71)
  have b170 : ¬ v 170 := u2x1 h.g40.c3614 (neg2 b71)
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d9077 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr z)
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : ¬ v 209 := u2x0 h.g42.c3935 (neg2 b241)
  exact u4x4 (d6817 v h) (neg2 b241) b209 b205 b206

theorem d9078 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : v 17 := u2x1 (d9072 v h) (neg2 b170)
  have b18 : v 18 := u2x1 (d4961 v h) (neg2 b170)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  exact u4x4 (d5019 v h) (neg2 b135) (neg2 b18) (neg2 b75) (neg2 b17)

theorem d9079 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : v 17 := u2x1 (d9072 v h) (neg2 b170)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b3 : v 3 := u2x1 (d9063 v h) (neg2 b135)
  have b6 : v 6 := u2x1 (d5400 v h) (neg2 b170)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d9084 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b67 : v 67 := u2x1 (d8703 v h) (neg2 b135)
  have b57 : v 57 := u2x1 h.g7.c599 (neg2 b67)
  exact u3x3 h.g8.c746 (neg2 b135) (neg2 b57) b2

theorem d9085 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b206 : v 206 := u2x1 (d9077 v h) (neg2 b241)
  have b81 : v 81 := u2x1 h.g13.c1166 (neg2 b241)
  exact u3x3 h.g12.c1033 (neg2 b206) (neg2 b81) b36

theorem d9086 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr z)
  have b206 : v 206 := u2x1 (d9077 v h) (neg2 b241)
  have b80 : v 80 := u2x1 h.g11.c1028 (neg2 b206)
  exact u3x3 h.g13.c1171 (neg2 b241) (neg2 b80) b29

theorem d9089 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b136 : ¬ v 136 := u2x1 h.g40.c3566 (neg2 b70)
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : ¬ v 135 := u2x1 h.g40.c3565 (neg2 b70)
  exact u5x5 (d4040 v h) (neg2 b70) b139 b136 b3 b135

theorem d9090 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr z)
  have b172 : ¬ v 172 := u2x1 h.g40.c3607 (neg2 b70)
  have b170 : ¬ v 170 := u2x1 h.g40.c3605 (neg2 b70)
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d9091 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr z)
  have b136 : ¬ v 136 := u2x1 h.g40.c3566 (neg2 b70)
  have b137 : ¬ v 137 := u2x1 h.g40.c3567 (neg2 b70)
  have b135 : ¬ v 135 := u2x1 h.g40.c3565 (neg2 b70)
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  exact u5x5 h.g8.c736 b135 b136 b137 b138 b139

theorem d9092 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b136 : ¬ v 136 := u2x1 h.g40.c3566 (neg2 b70)
  have b135 : ¬ v 135 := u2x1 h.g40.c3565 (neg2 b70)
  have b137 : ¬ v 137 := u2x1 h.g40.c3567 (neg2 b70)
  exact u4x4 (d5085 v h) b136 b137 b135 b6

theorem d9093 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  exact u3x3 h.g10.c906 (neg2 b173) (neg2 b91) b5

theorem d9094 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g7.c631 (neg2 b70) (neg2 b93) b17

theorem d9095 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g9.c769 (neg2 b138) (neg2 b93) b18

theorem d9096 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr z)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  exact u3x3 h.g9.c768 (neg2 b138) (neg2 b91) b2

theorem d9097 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : v 5 := u2x1 (d9093 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d9092 v h) (neg2 b70)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d9098 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b17 : v 17 := u2x1 (d9094 v h) (neg2 b70)
  have b3 : v 3 := u2x1 (d9089 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d9092 v h) (neg2 b70)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d9102 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 339 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b19 : ¬ v 19 := u2x1 (d9098 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g20.c1784 (neg2 b339) (neg2 b93) b19

theorem d9103 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 291 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b291 : v 291 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b19 : ¬ v 19 := u2x1 (d9098 v h) (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g16.c1412 (neg2 b291) (neg2 b93) b19

theorem d9107 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 244 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : ¬ v 244 := fun z => rejected (Or.inr z)
  have b243 : ¬ v 243 := u2x1 h.g42.c3937 (neg2 b209)
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b242 : ¬ v 242 := u2x1 h.g42.c3936 (neg2 b209)
  have b241 : ¬ v 241 := u2x1 h.g42.c3935 (neg2 b209)
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d9111 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b244 : v 244 := u2x1 (d9107 v h) (neg2 b209)
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  exact u3x3 h.g12.c1054 (neg2 b209) (neg2 b102) b36

theorem d9119 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 8 ∨ v 36 ∨ v 170 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b241 : ¬ v 241 := u2x0 (d8406 v h) b170
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b526 : ¬ v 526 := u2x0 h.g30.c2617 (neg2 b341)
  have b586 : ¬ v 586 := u3x0 h.g36.c3159 (neg2 b341) b36
  have b614 : ¬ v 614 := u3x0 h.g39.c3456 (neg2 b341) b36
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b525 : v 525 := u5x3 h.g30.c2619 b36 b523 b524 b526
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b299 : v 299 := u2x1 h.g30.c2613 (neg2 b525)
  have b10 : v 10 := u3x2 h.g24.c2186 (neg2 b413) (neg2 b299)
  have b37 : v 37 := u8x0 (d4233 v h) b242 b614 b586 b241 b240 (neg2 b299) (neg2 b81)
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33) (neg2 b37)

theorem d9122 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 8 ∨ v 20 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b65 : ¬ v 65 := u2x1 h.g13.c1148 b75
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b64 : ¬ v 64 := u2x1 h.g13.c1147 b75
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b543 : ¬ v 543 := u2x0 h.g31.c2708 (neg2 b81)
  have b571 : ¬ v 571 := u2x0 h.g34.c3005 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b426 : ¬ v 426 := u2x0 h.g25.c2228 (neg2 b341)
  have b458 : ¬ v 458 := u2x0 h.g27.c2354 (neg2 b341)
  have b446 : ¬ v 446 := u3x0 h.g26.c2319 (neg2 b341) b20
  have b414 : ¬ v 414 := u3x0 h.g25.c2193 (neg2 b341) b8
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b574 : ¬ v 574 := u3x0 h.g34.c3036 (neg2 b341) b8
  have b425 : v 425 := u5x3 h.g25.c2230 b8 b423 b424 b426
  have b457 : v 457 := u5x3 h.g27.c2356 b20 b455 b456 b458
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b281 : v 281 := u2x1 h.g25.c2224 (neg2 b425)
  have b293 : ¬ v 293 := u2x1 h.g25.c2225 (neg2 b425)
  have b287 : v 287 := u2x1 h.g26.c2350 (neg2 b457)
  have b18 : v 18 := u3x2 h.g26.c2310 (neg2 b445) (neg2 b281)
  have b517 : ¬ v 517 := u2x0 h.g29.c2592 (neg2 b281)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b518 : v 518 := u5x4 h.g30.c2597 b34 b515 b516 b517
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b573 : ¬ v 573 := u3x0 h.g34.c3026 (neg2 b281) b4
  have b545 : ¬ v 545 := u3x0 h.g31.c2729 (neg2 b281) b4
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b86 : ¬ v 86 := u8x4 (d6269 v h) b548 b456 b444 b475 b20 b62 b19
  have b93 : ¬ v 93 := u8x1 (d6887 v h) (neg2 b378) b475 b444 b576 b476 b19 b20
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b85 : ¬ v 85 := u5x0 h.g31.c2702 b543 b544 b545 b546
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b25 : v 25 := u4x2 (d8421 v h) b481 b480 b482
  have b5 : v 5 := u2x1 (d9056 v h) (neg2 b170)
  have b2 : v 2 := u2x1 (d9084 v h) (neg2 b135)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u11x11 (d6191 v h) b483 b26 b20 b487 b456 b455 b488 b484 b27 (neg2 b5) (neg2 b2)

theorem d9123 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b515 : ¬ v 515 := u2x0 h.g29.c2588 (neg2 b376)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b455 : ¬ v 455 := u2x0 h.g26.c2347 (neg2 b378)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b519 : ¬ v 519 := u2x0 h.g30.c2599 (neg2 b377)
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b520 : ¬ v 520 := u2x0 h.g30.c2600 b63
  have b516 : ¬ v 516 := u2x0 h.g29.c2589 b63
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b65 : ¬ v 65 := u2x1 h.g13.c1148 b75
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b64 : ¬ v 64 := u2x1 h.g13.c1147 b75
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b543 : ¬ v 543 := u2x0 h.g31.c2708 (neg2 b81)
  have b571 : ¬ v 571 := u2x0 h.g34.c3005 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b341 : ¬ v 341 := u7x0 (d9122 v h) b8 b20 b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b457 : ¬ v 457 := u2x0 h.g27.c2351 (neg2 b293)
  have b573 : ¬ v 573 := u3x0 h.g34.c3028 (neg2 b293) b8
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b545 : ¬ v 545 := u3x0 h.g31.c2731 (neg2 b293) b8
  have b445 : ¬ v 445 := u3x0 h.g26.c2311 (neg2 b293) b20
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b458 : v 458 := u5x4 h.g27.c2356 b20 b455 b456 b457
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  have b335 : v 335 := u2x1 h.g27.c2353 (neg2 b458)
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b18 : v 18 := u3x2 h.g26.c2318 (neg2 b446) (neg2 b329)
  have b522 : ¬ v 522 := u2x0 h.g30.c2606 (neg2 b335)
  have b6 : v 6 := u3x2 h.g25.c2192 (neg2 b414) (neg2 b335)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b574 : ¬ v 574 := u3x0 h.g34.c3034 (neg2 b329) b4
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b136 : ¬ v 136 := u3x0 h.g8.c757 (neg2 b81) b34
  have b517 : v 517 := u5x3 h.g30.c2597 b34 b515 b516 b518
  have b86 : ¬ v 86 := u8x4 (d6269 v h) b548 b456 b444 b475 b20 b62 b19
  have b93 : ¬ v 93 := u8x1 (d6887 v h) (neg2 b378) b475 b444 b576 b476 b19 b20
  have b521 : v 521 := u5x3 h.g30.c2608 b35 b519 b520 b522
  have b92 : ¬ v 92 := u5x0 h.g34.c2999 b571 b572 b573 b574
  have b85 : ¬ v 85 := u5x0 h.g31.c2702 b543 b544 b545 b546
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  have b5 : v 5 := u2x1 (d9056 v h) (neg2 b170)
  have b2 : v 2 := u2x1 (d9084 v h) (neg2 b135)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d9124 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 20 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u6x0 (d9123 v h) b20 b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b209 : ¬ v 209 := u2x0 (d9111 v h) b36
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b64 : ¬ v 64 := u2x1 h.g13.c1147 b75
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b19 : ¬ v 19 := u4x1 h.g4.c338 (neg2 b17) (neg2 b33) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b33) (neg2 b35)
  have b86 : ¬ v 86 := u8x4 (d6269 v h) b548 b456 b444 b475 b20 b62 b19
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d9125 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 16 ∨ ¬ v 102 ∨ v 6 ∨ v 35 ∨ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b614 : ¬ v 614 := u3x0 h.g39.c3455 (neg2 b335) b35
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  have b413 : v 413 := u4x2 h.g24.c2157 b411 b412 b414
  have b317 : v 317 := u2x1 h.g39.c3444 (neg2 b613)
  exact u3x3 h.g24.c2189 (neg2 b413) (neg2 b317) b16

theorem d9126 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 35 ∨ v 36 ∨ v 20 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b209 : ¬ v 209 := u2x0 (d9111 v h) b36
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b206 : ¬ v 206 := u3x0 h.g12.c1033 (neg2 b81) b36
  have b241 : ¬ v 241 := u2x0 (d9085 v h) b36
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b207 : ¬ v 207 := u3x0 h.g12.c1039 (neg2 b86) b20
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b335 : ¬ v 335 := u6x0 (d9125 v h) b16 (neg2 b102) b6 b35 b75
  have b446 : ¬ v 446 := u2x0 h.g26.c2316 b335
  have b445 : v 445 := u4x2 h.g26.c2283 b443 b444 b446
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b613 : ¬ v 613 := u3x0 h.g39.c3447 (neg2 b287) b35
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b614 : v 614 := u5x4 h.g38.c3419 (neg2 b102) b611 b612 b613
  have b365 : ¬ v 365 := u3x1 h.g25.c2197 (neg2 b414) b16
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d9127 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  have b456 : ¬ v 456 := u2x0 h.g26.c2348 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b59 : ¬ v 59 := u2x1 h.g13.c1142 b75
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b64 : ¬ v 64 := u2x1 h.g13.c1147 b75
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b8 : v 8 := u6x0 (d9123 v h) b20 b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33)
  have b209 : ¬ v 209 := u2x0 (d9111 v h) b36
  have b173 : ¬ v 173 := u3x0 (d4959 v h) b209 b20
  have b35 : ¬ v 35 := u6x0 (d9124 v h) b20 b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b6 : v 6 := u7x0 (d9126 v h) b35 b36 b20 b75 (neg2 b3) (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b86 : ¬ v 86 := u8x4 (d6269 v h) b548 b456 b444 b475 b20 b62 b19
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b18 : v 18 := u2x1 (d4961 v h) (neg2 b170)
  have b5 : v 5 := u2x1 (d9056 v h) (neg2 b170)
  have b2 : v 2 := u2x1 (d9084 v h) (neg2 b135)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b341 : ¬ v 341 := u7x0 (d6437 v h) b36 b524 b373 (neg2 b378) b7 b9
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b25 : v 25 := u13x4 (d7719 v h) b62 b341 b486 b482 (neg2 b2) (neg2 b5) (neg2 b3) b487 b483 (neg2 b17) (neg2 b18) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u6x6 (d5926 v h) (neg2 b170) b7 b26 b27 (neg2 b5) (neg2 b2)

theorem d9128 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 7 ∨ ¬ v 170 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b2 : v 2 := u2x1 (d9084 v h) (neg2 b135)
  have b5 : v 5 := u2x1 (d9056 v h) (neg2 b170)
  have b18 : v 18 := u2x1 (d4961 v h) (neg2 b170)
  have b27 : ¬ v 27 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b25)
  exact u6x6 (d5926 v h) (neg2 b170) b7 b26 b27 (neg2 b5) (neg2 b2)

theorem d9129 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 6 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u5x0 (d9127 v h) b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b483 : ¬ v 483 := u2x0 h.g28.c2462 (neg2 b376)
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b423 : ¬ v 423 := u2x0 h.g25.c2221 (neg2 b378)
  have b391 : ¬ v 391 := u2x0 h.g23.c2095 (neg2 b378)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b487 : ¬ v 487 := u2x0 h.g28.c2473 (neg2 b377)
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b424 : ¬ v 424 := u2x0 h.g25.c2222 b60
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b488 : ¬ v 488 := u2x0 h.g28.c2474 b62
  have b484 : ¬ v 484 := u2x0 h.g28.c2463 b62
  have b480 : ¬ v 480 := u2x0 h.g28.c2452 b62
  have b595 : ¬ v 595 := u2x0 h.g37.c3261 (neg2 b81)
  have b507 : ¬ v 507 := u2x0 h.g29.c2541 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b567 : ¬ v 567 := u2x0 h.g34.c2964 (neg2 b81)
  have b539 : ¬ v 539 := u2x0 h.g30.c2667 (neg2 b81)
  have b135 : v 135 := u2x1 (d4956 v h) (neg2 b170)
  have b18 : v 18 := u2x1 (d4961 v h) (neg2 b170)
  have b5 : v 5 := u2x1 (d9056 v h) (neg2 b170)
  have b1 : ¬ v 1 := u2x1 (d9070 v h) (neg2 b170)
  have b2 : v 2 := u2x1 (d9084 v h) (neg2 b135)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b25 : ¬ v 25 := u6x0 (d9128 v h) b7 (neg2 b170) (neg2 b6) (neg2 b3) (neg2 b17)
  have b27 : v 27 := u13x6 (d8539 v h) b391 b480 (neg2 b3) b567 b1 b7 b539 b595 b488 b25 (neg2 b6) b487
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b293 : v 293 := u8x0 (d7629 v h) b484 b483 b480 (neg2 b18) b26 b25 (neg2 b17)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b509 : ¬ v 509 := u3x0 h.g29.c2564 (neg2 b293) b36
  have b426 : v 426 := u5x4 h.g25.c2230 b8 b423 b424 b425
  have b510 : v 510 := u4x3 h.g29.c2535 b507 b508 b509
  have b329 : v 329 := u2x1 h.g25.c2227 (neg2 b426)
  exact u3x3 h.g29.c2570 (neg2 b510) (neg2 b329) b34

theorem d9130 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 414 ∨ ¬ v 293 ∨ v 35 ∨ v 36 ∨ v 444 ∨ v 508 ∨ v 612 ∨ v 443 ∨ ¬ v 378 ∨ ¬ v 377 ∨ ¬ v 3 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b614 : v 614 := u6x2 (d4167 v h) b36 b612 (neg2 b293) (neg2 b378) (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u3x3 h.g25.c2197 (neg2 b414) (neg2 b365) b16

theorem d9131 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 75 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b20 : v 20 := u5x0 (d9127 v h) b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b241 : ¬ v 241 := u2x0 (d9085 v h) b36
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b61 : ¬ v 61 := u2x1 h.g13.c1144 b75
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b583 : ¬ v 583 := u2x0 h.g35.c3128 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b443 : ¬ v 443 := u2x0 h.g26.c2289 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b170 : ¬ v 170 := u6x0 (d9129 v h) (neg2 b6) b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b341 : ¬ v 341 := u7x0 (d9119 v h) b8 b36 b170 b75 (neg2 b3) (neg2 b33)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b585 : ¬ v 585 := u3x0 h.g36.c3151 (neg2 b293) b36
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b526 : v 526 := u5x4 h.g30.c2619 b36 b523 b524 b525
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b347 : v 347 := u2x1 h.g30.c2616 (neg2 b526)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b102 : ¬ v 102 := u13x0 (d9130 v h) (neg2 b414) (neg2 b293) b35 b36 b444 b508 b612 b443 (neg2 b378) (neg2 b377) (neg2 b3) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b243 : v 243 := u5x3 h.g13.c1150 b240 b241 b242 b244
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d9132 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 3 ∨ ¬ v 33 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b240 : ¬ v 240 := u1x0 (d9064 v h) 
  have b81 : v 81 := u2x1 h.g13.c1141 b75
  have b62 : ¬ v 62 := u2x1 h.g13.c1145 b75
  have b60 : ¬ v 60 := u2x1 h.g13.c1143 b75
  have b63 : ¬ v 63 := u2x1 h.g13.c1146 b75
  have b378 : v 378 := u2x0 h.g27.c2406 (neg2 b81)
  have b411 : ¬ v 411 := u2x0 h.g24.c2163 (neg2 b81)
  have b475 : ¬ v 475 := u2x0 h.g27.c2415 (neg2 b81)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b583 : ¬ v 583 := u2x0 h.g35.c3128 (neg2 b81)
  have b584 : ¬ v 584 := u2x0 h.g36.c3139 (neg2 b81)
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b524 : ¬ v 524 := u2x0 h.g30.c2611 b63
  have b523 : ¬ v 523 := u2x0 h.g30.c2610 (neg2 b378)
  have b20 : v 20 := u5x0 (d9127 v h) b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b241 : ¬ v 241 := u2x0 (d9085 v h) b36
  have b6 : ¬ v 6 := u5x0 (d9131 v h) b75 (neg2 b3) (neg2 b33) (neg2 b17)
  have b170 : ¬ v 170 := u2x0 (d5400 v h) b6
  have b242 : ¬ v 242 := u2x0 (d8407 v h) b170
  have b341 : ¬ v 341 := u7x0 (d9119 v h) b8 b36 b170 b75 (neg2 b3) (neg2 b33)
  have b478 : ¬ v 478 := u2x0 h.g28.c2442 b341
  have b477 : v 477 := u4x2 h.g27.c2409 b475 b476 b478
  have b293 : v 293 := u2x1 h.g28.c2434 (neg2 b477)
  have b525 : ¬ v 525 := u2x0 h.g30.c2614 (neg2 b293)
  have b585 : ¬ v 585 := u3x0 h.g36.c3151 (neg2 b293) b36
  have b413 : ¬ v 413 := u3x0 h.g24.c2185 (neg2 b293) b8
  have b526 : v 526 := u5x4 h.g30.c2619 b36 b523 b524 b525
  have b414 : v 414 := u4x3 h.g24.c2157 b411 b412 b413
  have b347 : v 347 := u2x1 h.g30.c2616 (neg2 b526)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b102 : ¬ v 102 := u6x5 (d4167 v h) b36 b612 b614 (neg2 b293) (neg2 b378)
  have b95 : ¬ v 95 := u5x0 h.g35.c3122 b583 b584 b585 b586
  have b244 : ¬ v 244 := u2x0 h.g13.c1188 b102
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u5x5 h.g13.c1150 b240 b241 b242 b243 b244

theorem d9156 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 4 ∨ ¬ v 85 ∨ v 6 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b543 : ¬ v 543 := u2x0 h.g31.c2707 (neg2 b80)
  have b443 : ¬ v 443 := u2x0 h.g26.c2288 (neg2 b80)
  have b411 : ¬ v 411 := u2x0 h.g24.c2162 (neg2 b80)
  have b64 : ¬ v 64 := u2x1 h.g11.c1009 b74
  have b60 : ¬ v 60 := u2x1 h.g11.c1005 b74
  have b61 : ¬ v 61 := u2x1 h.g11.c1006 b74
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b412 : ¬ v 412 := u2x0 h.g24.c2173 b60
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  exact u9x9 (d8350 v h) b412 b544 b6 b444 b443 b4 b543 (neg2 b85) b411

theorem d9176 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 359 ∨ ¬ v 23 ∨ ¬ v 19 ∨ ¬ v 335 := by
  apply Classical.byContradiction
  intro rejected
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x2 h.g31.c2697 (neg2 b542) (neg2 b335)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  exact u4x4 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19) (neg2 b23)

theorem d9181 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b136 : ¬ v 136 := u2x1 (d5409 v h) (neg2 b59)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b68 : ¬ v 68 := u2x0 h.g7.c615 (neg2 b59)
  have b135 : ¬ v 135 := u2x0 h.g8.c738 (neg2 b59)
  have b170 : ¬ v 170 := u2x0 (d9079 v h) (neg2 b19)
  have b172 : v 172 := u3x0 (d8409 v h) b173 b170
  have b6 : v 6 := u5x0 (d8474 v h) b173 b136 b170 b135
  have b138 : ¬ v 138 := u2x0 h.g41.c3727 (neg2 b172)
  have b17 : v 17 := u4x2 (d8371 v h) (neg2 b172) b67 b68
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  exact u3x3 (d7336 v h) (neg2 b137) b3 (neg2 b59)

theorem d9192 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 614 ∨ ¬ v 36 ∨ ¬ v 7 ∨ ¬ v 542 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : v 614 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  have b39 : v 39 := u3x2 h.g39.c3459 (neg2 b614) (neg2 b359)
  exact u4x4 h.g1.c105 (neg2 b7) (neg2 b13) (neg2 b36) (neg2 b39)

theorem d9253 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 293 ∨ v 540 ∨ v 539 ∨ v 118 ∨ v 542 ∨ ¬ v 59 ∨ v 25 ∨ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b74 : v 74 := u2x0 h.g11.c1004 (neg2 b59)
  have b115 : ¬ v 115 := u2x0 h.g7.c672 (neg2 b74)
  have b67 : ¬ v 67 := u2x0 h.g7.c600 (neg2 b59)
  have b116 : ¬ v 116 := u2x0 h.g7.c673 b58
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b541 : ¬ v 541 := u3x0 h.g31.c2690 (neg2 b293) b7
  have b84 : ¬ v 84 := u5x0 h.g30.c2661 b539 b540 b541 b542
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b117 : ¬ v 117 := u2x0 h.g7.c675 b84
  have b70 : v 70 := u5x3 h.g7.c598 b67 b68 b69 b71
  have b119 : v 119 := u6x5 h.g8.c684 b25 b115 b116 b117 b118
  have b209 : v 209 := u4x1 (d7701 v h) (neg2 b70) b7 b205
  have b101 : ¬ v 101 := u2x1 h.g8.c682 (neg2 b119)
  exact u2x2 h.g12.c1050 (neg2 b209) b101

theorem d9254 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 209 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b18 : v 18 := u2x1 (d9095 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b20 : v 20 := u3x2 (d4959 v h) (neg2 b173) b209
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d9261 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 375 ∨ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr z))
  have b372 : ¬ v 372 := u2x0 h.g23.c2033 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  exact u4x4 h.g23.c2031 b372 b373 b374 b375

theorem d9263 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 209 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr z)
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b7 : v 7 := u4x2 (d7701 v h) (neg2 b70) b209 b205
  exact u3x3 (d9254 v h) (neg2 b70) b209 (neg2 b7)

theorem d9301 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 32 ∨ ¬ v 94 ∨ ¬ v 61 ∨ ¬ v 58 ∨ ¬ v 84 ∨ ¬ v 102 ∨ v 612 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  exact u11x11 (d5088 v h) b32 b368 b320 b612 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318

theorem d9345 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 33 ∨ ¬ v 509 ∨ ¬ v 25 ∨ ¬ v 477 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g29.c2562 (neg2 b509) (neg2 b281)
  have b26 : v 26 := u3x2 h.g28.c2436 (neg2 b477) (neg2 b281)
  exact u4x4 h.g5.c421 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d9400 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 94 ∨ ¬ v 20 ∨ v 36 ∨ ¬ v 18 ∨ v 612 ∨ ¬ v 60 ∨ ¬ v 24 ∨ ¬ v 507 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b209 : ¬ v 209 := u2x0 (d9111 v h) b36
  have b70 : ¬ v 70 := u2x0 (d9263 v h) b209
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b378 : ¬ v 378 := u3x1 h.g29.c2547 (neg2 b507) b36
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b83 : ¬ v 83 := u2x1 h.g29.c2543 (neg2 b507)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b82 : ¬ v 82 := u2x1 h.g29.c2542 (neg2 b507)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d8511 v h) b170
  have b241 : ¬ v 241 := u2x0 (d8406 v h) b170
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b342 : ¬ v 342 := u2x0 h.g20.c1799 (neg2 b61)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b294 : ¬ v 294 := u2x0 h.g16.c1427 (neg2 b61)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b320 : ¬ v 320 := u3x0 h.g18.c1630 (neg2 b84) b15
  have b368 : ¬ v 368 := u3x0 h.g22.c2002 (neg2 b84) b15
  have b207 : ¬ v 207 := u3x0 h.g12.c1037 (neg2 b84) b7
  have b344 : ¬ v 344 := u3x0 h.g20.c1820 (neg2 b84) b7
  have b296 : ¬ v 296 := u3x0 h.g16.c1448 (neg2 b84) b7
  have b244 : v 244 := u7x2 (d6837 v h) b241 b207 b205 b206 b36 b170
  have b102 : v 102 := u2x1 h.g13.c1188 (neg2 b244)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b32 : v 32 := u11x0 (d5088 v h) b368 b320 b612 (neg2 b102) (neg2 b94) b367 b319 b611 b366 b318
  have b28 : ¬ v 28 := u4x2 h.g4.c330 (neg2 b20) (neg2 b24) (neg2 b32)
  have b26 : ¬ v 26 := u4x2 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b32)
  have b476 : v 476 := u12x5 (d5231 v h) b28 b343 b295 b298 b346 b342 b294 (neg2 b94) b296 b344 b475
  exact u3x3 h.g27.c2428 (neg2 b476) (neg2 b60) b26

theorem d9401 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 20 ∨ v 36 ∨ v 411 ∨ ¬ v 66 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b170 : ¬ v 170 := u2x0 h.g10.c878 (neg2 b61)
  have b206 : ¬ v 206 := u2x0 (d8511 v h) b170
  have b241 : ¬ v 241 := u2x0 (d8406 v h) b170
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b207 : ¬ v 207 := u2x1 h.g41.c3767 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b208 : v 208 := u7x1 (d6042 v h) b207 b36 b206 b241 b205 b170
  have b413 : ¬ v 413 := u4x2 h.g41.c3731 (neg2 b138) (neg2 b173) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3732 (neg2 b138) (neg2 b173) (neg2 b444)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  exact u3x3 h.g24.c2181 (neg2 b412) (neg2 b66) b16

theorem d9402 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ ¬ v 66 ∨ ¬ v 507 ∨ ¬ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b376 : ¬ v 376 := u3x1 h.g29.c2545 (neg2 b507) b34
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b18 : v 18 := u3x2 h.g26.c2302 (neg2 b444) (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b24 : v 24 := u3x2 h.g26.c2307 (neg2 b444) (neg2 b66)
  have b58 : ¬ v 58 := u2x1 h.g29.c2537 (neg2 b507)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g29.c2538 (neg2 b507)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b67 : ¬ v 67 := u2x0 h.g7.c602 (neg2 b61)
  have b135 : ¬ v 135 := u2x0 h.g8.c740 (neg2 b61)
  have b209 : ¬ v 209 := u2x0 (d9111 v h) b36
  have b378 : ¬ v 378 := u3x1 h.g29.c2547 (neg2 b507) b36
  have b70 : ¬ v 70 := u2x0 (d9263 v h) b209
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b69 : v 69 := u5x2 h.g7.c598 b67 b68 b70 b71
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b138 : ¬ v 138 := u6x0 (d9401 v h) (neg2 b20) b36 b411 (neg2 b66) (neg2 b444)
  have b137 : v 137 := u5x2 h.g8.c736 b135 b136 b138 b139
  have b2 : v 2 := u4x1 (d4333 v h) (neg2 b137) b68 b67
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b94 : ¬ v 94 := u10x1 (d9400 v h) (neg2 b2) (neg2 b20) b36 (neg2 b18) b612 (neg2 b60) (neg2 b24) (neg2 b507) (neg2 b61)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : v 213 := u5x3 (d5452 v h) b376 b212 b214 b7
  exact u2x2 h.g12.c1064 (neg2 b213) b94

theorem d9406 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 95 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  exact u4x4 h.g5.c436 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d9413 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 4 ∨ ¬ v 69 ∨ ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b49) (neg2 b50)

theorem d9424 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 173 ∨ ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b170 : v 170 := u4x3 (d4810 v h) (neg2 b137) b6 b173
  exact u2x2 (d5400 v h) (neg2 b170) b6

theorem d9425 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 477 ∨ ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b244 : ¬ v 244 := u4x1 h.g42.c3939 (neg2 b209) (neg2 b477) (neg2 b507)
  exact u2x2 (d9107 v h) (neg2 b209) b244

theorem d9426 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 477 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b244 : ¬ v 244 := u4x1 h.g42.c3941 (neg2 b209) (neg2 b477) (neg2 b508)
  exact u2x2 (d9107 v h) (neg2 b209) b244

theorem d9427 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 209 ∨ ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b244 : ¬ v 244 := u4x1 h.g42.c3940 (neg2 b209) (neg2 b478) (neg2 b507)
  exact u2x2 (d9107 v h) (neg2 b209) b244

theorem d9428 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 478 ∨ ¬ v 509 := by
  apply Classical.byContradiction
  intro rejected
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b244 : ¬ v 244 := u4x1 h.g42.c3943 (neg2 b209) (neg2 b478) (neg2 b509)
  exact u2x2 (d9107 v h) (neg2 b209) b244

theorem d9429 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 209 ∨ ¬ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b244 : ¬ v 244 := u4x1 h.g42.c3942 (neg2 b209) (neg2 b478) (neg2 b508)
  exact u2x2 (d9107 v h) (neg2 b209) b244

theorem d9430 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 445 ∨ ¬ v 414 := by
  apply Classical.byContradiction
  intro rejected
  have b170 : v 170 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b135 : ¬ v 135 := u4x0 h.g40.c3709 (neg2 b170) (neg2 b414) (neg2 b445)
  exact u2x2 (d4956 v h) (neg2 b170) b135

theorem d9440 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 375 ∨ ¬ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b135 : v 135 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b67 : ¬ v 67 := u4x0 h.g40.c3549 (neg2 b135) (neg2 b375) (neg2 b413)
  exact u2x2 (d8703 v h) (neg2 b135) b67

theorem d9443 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 375 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u4x1 h.g40.c3570 (neg2 b70) (neg2 b375) (neg2 b411)
  exact u2x2 (d9091 v h) (neg2 b70) b138

theorem d9444 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 375 ∨ ¬ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u4x1 h.g40.c3573 (neg2 b70) (neg2 b375) (neg2 b413)
  exact u2x2 (d9091 v h) (neg2 b70) b138

theorem d9446 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 412 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u4x1 h.g40.c3572 (neg2 b70) (neg2 b375) (neg2 b412)
  exact u2x2 (d9091 v h) (neg2 b70) b138

theorem d9447 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 411 ∨ ¬ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u4x1 h.g40.c3569 (neg2 b70) (neg2 b374) (neg2 b411)
  exact u2x2 (d9091 v h) (neg2 b70) b138

theorem d9451 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 373 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u4x1 h.g40.c3568 (neg2 b70) (neg2 b373) (neg2 b411)
  exact u2x2 (d9091 v h) (neg2 b70) b138

theorem d9452 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 374 ∨ ¬ v 412 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b412 : v 412 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u4x1 h.g40.c3571 (neg2 b70) (neg2 b374) (neg2 b412)
  exact u2x2 (d9091 v h) (neg2 b70) b138

theorem d9453 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 209 ∨ ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b209 : v 209 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b244 : ¬ v 244 := u4x1 h.g42.c3938 (neg2 b209) (neg2 b476) (neg2 b507)
  exact u2x2 (d9107 v h) (neg2 b209) b244

theorem d9461 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 59 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u4x2 (d4881 v h) (neg2 b172) (neg2 b1) (neg2 b59)
  exact u3x3 (d4104 v h) (neg2 b59) b69 (neg2 b172)

theorem d9463 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 92 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b136 : v 136 := u4x3 (d8664 v h) b6 (neg2 b92) (neg2 b69)
  exact u2x2 h.g40.c3558 (neg2 b69) (neg2 b136)

theorem d9466 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 8 ∨ ¬ v 476 ∨ ¬ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b580 : v 580 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : ¬ v 62 := u5x3 (d5621 v h) (neg2 b580) (neg2 b476) (neg2 b14) (neg2 b8)
  exact u2x2 h.g27.c2425 (neg2 b476) b62

theorem d9471 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 138 ∨ ¬ v 173 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b412 : v 412 := u5x2 (d7328 v h) (neg2 b443) b411 (neg2 b173) (neg2 b138)
  exact u4x4 h.g41.c3728 (neg2 b138) (neg2 b173) (neg2 b412) (neg2 b443)

theorem d9472 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 508 ∨ ¬ v 53 ∨ ¬ v 612 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b63 : ¬ v 63 := u5x4 (d8310 v h) (neg2 b612) (neg2 b508) (neg2 b53) (neg2 b56)
  exact u2x2 h.g29.c2551 (neg2 b508) b63

theorem d9475 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 138 ∨ ¬ v 25 ∨ ¬ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b170 : v 170 := u5x4 (d8760 v h) (neg2 b138) (neg2 b17) (neg2 b25) (neg2 b94)
  exact u2x2 h.g41.c3725 (neg2 b138) (neg2 b170)

theorem d9478 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 6 ∨ ¬ v 85 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : ¬ v 80 := u5x4 (d9156 v h) b74 b4 (neg2 b85) b6
  exact u2x2 h.g11.c1003 b74 b80

theorem d9479 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ v 19 ∨ ¬ v 86 ∨ ¬ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b547 : v 547 := u6x2 (d8411 v h) (neg2 b275) (neg2 b323) b17 b19 (neg2 b86)
  exact u2x2 (d8422 v h) (neg2 b547) b17

theorem d9481 (v : Nat → Prop) (h : Inputs v) : v 381 ∨ ¬ v 21 ∨ ¬ v 86 ∨ ¬ v 24 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : ¬ v 381 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b65 : ¬ v 65 := u6x4 (d4287 v h) (neg2 b172) (neg2 b86) (neg2 b24) b381 (neg2 b21)
  exact u2x2 h.g33.c2950 b381 b65

theorem d9484 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 40 ∨ v 35 ∨ ¬ v 102 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u6x3 (d5250 v h) b72 b444 (neg2 b102) b35 b40
  exact u2x2 h.g8.c727 b72 b78

theorem d9490 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 12 ∨ v 18 ∨ v 149 ∨ v 147 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : v 78 := u6x3 (d8263 v h) (neg2 b411) b149 b18 b147 b12
  exact u2x2 h.g24.c2160 (neg2 b411) (neg2 b78)

theorem d9495 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 275 ∨ v 33 ∨ v 37 ∨ v 9 ∨ ¬ v 379 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b510 : v 510 := u7x2 (d8435 v h) (neg2 b275) (neg2 b323) b37 b9 (neg2 b379) b33
  exact u3x3 h.g29.c2569 (neg2 b510) (neg2 b323) b33

theorem d9498 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 20 ∨ v 17 ∨ v 476 ∨ v 475 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b393 : v 393 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b443 : v 443 := u7x1 (d6210 v h) (neg2 b393) b20 b17 b475 b476 b444
  exact u2x2 (d8425 v h) b17 (neg2 b443)

theorem d9508 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 80 ∨ v 19 ∨ v 444 ∨ ¬ v 93 ∨ ¬ v 62 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u8x1 (d6022 v h) (neg2 b80) b443 b20 (neg2 b93) (neg2 b62) b444 b19
  exact u2x2 h.g27.c2426 (neg2 b476) (neg2 b80)

theorem d9525 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 86 ∨ ¬ v 62 ∨ v 476 ∨ v 443 ∨ v 19 ∨ v 547 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : v 444 := u9x4 (d5899 v h) b20 (neg2 b62) b475 (neg2 b86) b476 b547 b443 b19
  exact u3x3 h.g26.c2303 (neg2 b444) (neg2 b62) b20

theorem d9527 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 6 ∨ ¬ v 21 ∨ v 10 ∨ v 60 ∨ v 444 ∨ v 18 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b443 : v 443 := u9x3 (d6463 v h) (neg2 b21) b60 (neg2 b78) (neg2 b19) b6 b444 b18 b10
  exact u2x2 h.g26.c2286 (neg2 b443) (neg2 b78)

theorem d9531 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 93 ∨ v 575 ∨ v 476 ∨ v 475 ∨ v 19 ∨ ¬ v 62 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b444 : v 444 := u9x4 (d5988 v h) b20 (neg2 b93) b475 (neg2 b62) b476 b443 b575 b19
  exact u3x3 h.g26.c2303 (neg2 b444) (neg2 b62) b20

theorem d9547 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 18 ∨ v 27 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u10x2 (d6923 v h) (neg2 b18) (neg2 b6) b20 (neg2 b36) b27 (neg2 b8) (neg2 b5) (neg2 b3) (neg2 b2)
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d9567 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 86 ∨ v 19 ∨ v 336 ∨ v 340 ∨ v 288 ∨ v 292 ∨ v 291 ∨ v 443 ∨ v 339 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : v 444 := u11x4 (d5894 v h) (neg2 b79) (neg2 b86) b336 b288 b292 b340 b339 b291 b443 b19
  exact u2x2 h.g26.c2300 (neg2 b444) (neg2 b79)

theorem d9571 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 340 ∨ v 336 ∨ v 19 ∨ v 288 ∨ ¬ v 85 ∨ ¬ v 93 ∨ v 292 ∨ v 6 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b443 : v 443 := u11x1 (d6348 v h) (neg2 b79) b292 b340 (neg2 b93) (neg2 b85) b444 b336 b288 b6 b19
  exact u2x2 h.g26.c2287 (neg2 b443) (neg2 b79)

theorem d9644 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b170 : ¬ v 170 := u2x1 h.g41.c3725 (neg2 b138)
  have b172 : ¬ v 172 := u2x1 h.g41.c3727 (neg2 b138)
  have b173 : v 173 := u3x1 (d8409 v h) b172 b170
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  exact u3x3 h.g9.c769 (neg2 b138) (neg2 b93) b18

theorem d9647 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 385 ∨ v 384 ∨ v 386 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inl z))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b383 : v 383 := u5x1 h.g23.c2082 b2 b384 b385 b386
  exact u2x2 h.g23.c2073 (neg2 b383) (neg2 b376)

theorem d9648 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 390 ∨ v 388 ∨ v 5 ∨ v 389 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inl z))
  have b388 : ¬ v 388 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b387 : v 387 := u5x1 h.g23.c2093 b5 b388 b389 b390
  exact u2x2 h.g23.c2084 (neg2 b387) (neg2 b377)

theorem d9649 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 393 ∨ v 394 ∨ v 392 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inl z))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b392 : ¬ v 392 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b391 : v 391 := u5x1 h.g23.c2104 b7 b392 b393 b394
  exact u2x2 h.g23.c2095 (neg2 b391) (neg2 b378)

theorem d9650 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 9 ∨ v 397 ∨ v 396 ∨ v 398 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b396 : ¬ v 396 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b395 : v 395 := u5x1 h.g24.c2115 b9 b396 b397 b398
  exact u2x2 h.g23.c2106 (neg2 b395) (neg2 b379)

theorem d9651 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 11 ∨ v 401 ∨ v 400 ∨ v 402 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b400 : ¬ v 400 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b399 : v 399 := u5x1 h.g24.c2126 b11 b400 b401 b402
  exact u2x2 h.g24.c2117 (neg2 b399) (neg2 b380)

theorem d9652 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 406 ∨ v 405 ∨ v 404 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inl z))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b404 : ¬ v 404 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b403 : v 403 := u5x1 h.g24.c2137 b13 b404 b405 b406
  exact u2x2 h.g24.c2128 (neg2 b403) (neg2 b381)

theorem d9653 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 409 ∨ v 410 ∨ v 408 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inl z))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b408 : ¬ v 408 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b407 : v 407 := u5x1 h.g24.c2148 b15 b408 b409 b410
  exact u2x2 h.g24.c2139 (neg2 b407) (neg2 b382)

theorem d9654 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 109 ∨ v 108 ∨ v 3 ∨ v 106 ∨ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inl z))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : v 105 := u6x1 h.g7.c656 b3 b106 b107 b108 b109
  exact u2x2 h.g7.c644 (neg2 b105) (neg2 b72)

theorem d9656 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 114 ∨ v 113 ∨ v 111 ∨ v 17 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : v 110 := u6x1 h.g7.c670 b17 b111 b112 b113 b114
  exact u2x2 h.g7.c658 (neg2 b110) (neg2 b73)

theorem d9658 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 119 ∨ v 117 ∨ v 116 ∨ v 25 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inl z))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b115 : v 115 := u6x1 h.g8.c684 b25 b116 b117 b118 b119
  exact u2x2 h.g7.c672 (neg2 b115) (neg2 b74)

theorem d9660 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 124 ∨ v 33 ∨ v 123 ∨ v 122 ∨ v 121 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b120 : v 120 := u6x1 h.g8.c698 b33 b121 b122 b123 b124
  exact u2x2 h.g8.c686 (neg2 b120) (neg2 b75)

theorem d9662 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 127 ∨ v 128 ∨ v 126 ∨ v 129 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b125 : v 125 := u6x1 h.g8.c712 b41 b126 b127 b128 b129
  exact u2x2 h.g8.c700 (neg2 b125) (neg2 b76)

theorem d9664 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 132 ∨ v 133 ∨ v 131 ∨ v 49 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b130 : v 130 := u6x1 h.g8.c726 b49 b131 b132 b133 b134
  exact u2x2 h.g8.c714 (neg2 b130) (neg2 b77)

theorem d9666 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 144 ∨ v 143 ∨ v 141 ∨ v 2 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b140 : v 140 := u6x1 h.g9.c794 b2 b141 b142 b143 b144
  exact u2x2 h.g9.c782 (neg2 b140) (neg2 b57)

theorem d9667 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 144 ∨ v 143 ∨ v 141 ∨ v 2 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b141 : ¬ v 141 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b140 : v 140 := u6x1 h.g9.c794 b2 b141 b142 b143 b144
  exact u2x2 h.g9.c781 (neg2 b140) b72

theorem d9668 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 149 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b145 : v 145 := u6x1 h.g9.c808 b18 b146 b147 b148 b149
  exact u2x2 h.g9.c796 (neg2 b145) (neg2 b73)

theorem d9670 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 154 ∨ v 151 ∨ v 153 ∨ v 152 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b150 : v 150 := u6x1 h.g9.c822 b26 b151 b152 b153 b154
  exact u2x2 h.g9.c810 (neg2 b150) (neg2 b74)

theorem d9672 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 158 ∨ v 159 ∨ v 156 ∨ v 157 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b155 : v 155 := u6x1 h.g9.c836 b34 b156 b157 b158 b159
  exact u2x2 h.g9.c824 (neg2 b155) (neg2 b75)

theorem d9674 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 163 ∨ v 162 ∨ v 161 ∨ v 42 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b160 : v 160 := u6x1 h.g9.c850 b42 b161 b162 b163 b164
  exact u2x2 h.g9.c838 (neg2 b160) (neg2 b76)

theorem d9675 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 163 ∨ v 162 ∨ v 161 ∨ v 42 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b160 : v 160 := u6x1 h.g9.c850 b42 b161 b162 b163 b164
  exact u2x2 h.g9.c837 (neg2 b160) b72

theorem d9676 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 168 ∨ v 166 ∨ v 169 ∨ v 167 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b165 : v 165 := u6x1 h.g10.c864 b50 b166 b167 b168 b169
  exact u2x2 h.g9.c852 (neg2 b165) (neg2 b77)

theorem d9678 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 179 ∨ v 177 ∨ v 5 ∨ v 176 ∨ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b175 : v 175 := u6x1 h.g10.c932 b5 b176 b177 b178 b179
  exact u2x2 h.g10.c920 (neg2 b175) (neg2 b57)

theorem d9680 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 184 ∨ v 183 ∨ v 181 ∨ v 182 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b180 : v 180 := u6x1 h.g11.c946 b6 b181 b182 b183 b184
  exact u2x2 h.g10.c934 (neg2 b180) (neg2 b72)

theorem d9682 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 189 ∨ v 186 ∨ v 188 ∨ v 187 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b185 : v 185 := u6x1 h.g11.c960 b27 b186 b187 b188 b189
  exact u2x2 h.g11.c948 (neg2 b185) (neg2 b74)

theorem d9684 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 193 ∨ v 194 ∨ v 191 ∨ v 35 ∨ v 192 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b190 : v 190 := u6x1 h.g11.c974 b35 b191 b192 b193 b194
  exact u2x2 h.g11.c962 (neg2 b190) (neg2 b75)

theorem d9686 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 198 ∨ v 196 ∨ v 199 ∨ v 197 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b195 : v 195 := u6x1 h.g11.c988 b43 b196 b197 b198 b199
  exact u2x2 h.g11.c976 (neg2 b195) (neg2 b76)

theorem d9688 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 203 ∨ v 201 ∨ v 204 ∨ v 202 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inl z))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b200 : v 200 := u6x1 h.g11.c1002 b51 b201 b202 b203 b204
  exact u2x2 h.g11.c990 (neg2 b200) (neg2 b77)

theorem d9690 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 7 ∨ v 213 ∨ v 211 ∨ v 212 ∨ v 214 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b210 : v 210 := u6x1 h.g12.c1070 b7 b211 b212 b213 b214
  exact u2x2 h.g12.c1058 (neg2 b210) (neg2 b57)

theorem d9692 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 218 ∨ v 219 ∨ v 216 ∨ v 8 ∨ v 217 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b216 : ¬ v 216 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b215 : v 215 := u6x1 h.g12.c1084 b8 b216 b217 b218 b219
  exact u2x2 h.g12.c1072 (neg2 b215) (neg2 b72)

theorem d9694 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 224 ∨ v 223 ∨ v 221 ∨ v 20 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b220 : v 220 := u6x1 h.g12.c1098 b20 b221 b222 b223 b224
  exact u2x2 h.g12.c1086 (neg2 b220) (neg2 b73)

theorem d9696 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 36 ∨ v 226 ∨ v 229 ∨ v 227 ∨ v 228 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : v 225 := u6x1 h.g12.c1112 b36 b226 b227 b228 b229
  exact u2x2 h.g12.c1100 (neg2 b225) (neg2 b75)

theorem d9698 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 233 ∨ v 234 ∨ v 231 ∨ v 44 ∨ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b230 : v 230 := u6x1 h.g13.c1126 b44 b231 b232 b233 b234
  exact u2x2 h.g13.c1114 (neg2 b230) (neg2 b76)

theorem d9700 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 52 ∨ v 238 ∨ v 236 ∨ v 237 ∨ v 239 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : v 235 := u6x1 h.g13.c1140 b52 b236 b237 b238 b239
  exact u2x2 h.g13.c1128 (neg2 b235) (neg2 b77)

theorem d9702 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 248 ∨ v 249 ∨ v 246 ∨ v 9 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b245 : v 245 := u6x1 h.g14.c1208 b9 b246 b247 b248 b249
  exact u2x2 h.g13.c1196 (neg2 b245) (neg2 b57)

theorem d9704 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 254 ∨ v 10 ∨ v 251 ∨ v 252 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b250 : v 250 := u6x1 h.g14.c1222 b10 b251 b252 b253 b254
  exact u2x2 h.g14.c1210 (neg2 b250) (neg2 b72)

theorem d9706 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 259 ∨ v 21 ∨ v 256 ∨ v 257 ∨ v 258 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b256 : ¬ v 256 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b255 : v 255 := u6x1 h.g14.c1236 b21 b256 b257 b258 b259
  exact u2x2 h.g14.c1224 (neg2 b255) (neg2 b73)

theorem d9708 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 264 ∨ v 262 ∨ v 261 ∨ v 29 ∨ v 263 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b264 : ¬ v 264 := fun z => rejected (Or.inr (Or.inl z))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b260 : v 260 := u6x1 h.g14.c1250 b29 b261 b262 b263 b264
  exact u2x2 h.g14.c1238 (neg2 b260) (neg2 b74)

theorem d9710 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 268 ∨ v 267 ∨ v 266 ∨ v 45 ∨ v 269 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b265 : v 265 := u6x1 h.g14.c1264 b45 b266 b267 b268 b269
  exact u2x2 h.g14.c1252 (neg2 b265) (neg2 b76)

theorem d9712 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 273 ∨ v 272 ∨ v 271 ∨ v 53 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b270 : v 270 := u6x1 h.g14.c1278 b53 b271 b272 b273 b274
  exact u2x2 h.g14.c1266 (neg2 b270) (neg2 b77)

theorem d9714 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 376 ∨ v 385 ∨ v 386 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b384 : v 384 := u5x2 (d9647 v h) (neg2 b376) b385 b386 b2
  exact u2x2 h.g23.c2074 (neg2 b384) b59

theorem d9715 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 376 ∨ v 385 ∨ v 386 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b385 : ¬ v 385 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b384 : v 384 := u5x2 (d9647 v h) (neg2 b376) b385 b386 b2
  exact u2x2 h.g23.c2075 (neg2 b384) (neg2 b60)

theorem d9716 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 377 ∨ v 390 ∨ v 5 ∨ v 389 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b388 : v 388 := u5x2 (d9648 v h) (neg2 b377) b390 b5 b389
  exact u2x2 h.g23.c2085 (neg2 b388) b59

theorem d9717 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 377 ∨ v 390 ∨ v 5 ∨ v 389 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b388 : v 388 := u5x2 (d9648 v h) (neg2 b377) b390 b5 b389
  exact u2x2 h.g23.c2086 (neg2 b388) (neg2 b61)

theorem d9718 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 378 ∨ v 393 ∨ v 394 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b392 : v 392 := u5x3 (d9649 v h) (neg2 b378) b393 b394 b7
  exact u2x2 h.g23.c2096 (neg2 b392) b59

theorem d9719 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 378 ∨ v 393 ∨ v 394 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b393 : ¬ v 393 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b394 : ¬ v 394 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b392 : v 392 := u5x3 (d9649 v h) (neg2 b378) b393 b394 b7
  exact u2x2 h.g23.c2097 (neg2 b392) (neg2 b62)

theorem d9720 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 379 ∨ v 9 ∨ v 397 ∨ v 398 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b396 : v 396 := u5x3 (d9650 v h) (neg2 b379) b9 b397 b398
  exact u2x2 h.g23.c2107 (neg2 b396) b59

theorem d9721 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 379 ∨ v 9 ∨ v 397 ∨ v 398 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b397 : ¬ v 397 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b396 : v 396 := u5x3 (d9650 v h) (neg2 b379) b9 b397 b398
  exact u2x2 h.g23.c2108 (neg2 b396) (neg2 b63)

theorem d9722 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 380 ∨ v 11 ∨ v 401 ∨ v 402 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b400 : v 400 := u5x3 (d9651 v h) (neg2 b380) b11 b401 b402
  exact u2x2 h.g24.c2118 (neg2 b400) b59

theorem d9723 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 380 ∨ v 11 ∨ v 401 ∨ v 402 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b401 : ¬ v 401 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b402 : ¬ v 402 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b400 : v 400 := u5x3 (d9651 v h) (neg2 b380) b11 b401 b402
  exact u2x2 h.g24.c2119 (neg2 b400) (neg2 b64)

theorem d9724 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 381 ∨ v 406 ∨ v 405 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b404 : v 404 := u5x3 (d9652 v h) (neg2 b381) b406 b405 b13
  exact u2x2 h.g24.c2129 (neg2 b404) b59

theorem d9725 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 381 ∨ v 406 ∨ v 405 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b406 : ¬ v 406 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b405 : ¬ v 405 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b404 : v 404 := u5x3 (d9652 v h) (neg2 b381) b406 b405 b13
  exact u2x2 h.g24.c2130 (neg2 b404) (neg2 b65)

theorem d9726 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 382 ∨ v 409 ∨ v 410 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b408 : v 408 := u5x3 (d9653 v h) (neg2 b382) b409 b410 b15
  exact u2x2 h.g24.c2140 (neg2 b408) b59

theorem d9727 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 382 ∨ v 409 ∨ v 410 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b409 : ¬ v 409 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b408 : v 408 := u5x3 (d9653 v h) (neg2 b382) b409 b410 b15
  exact u2x2 h.g24.c2141 (neg2 b408) (neg2 b66)

theorem d9728 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 3 ∨ v 418 ∨ v 417 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b416 : v 416 := u4x0 (d8429 v h) b417 b418 b3
  exact u2x2 h.g25.c2200 (neg2 b416) b60

theorem d9729 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 3 ∨ v 418 ∨ v 417 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b418 : ¬ v 418 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b417 : ¬ v 417 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b416 : v 416 := u4x0 (d8429 v h) b417 b418 b3
  exact u2x2 h.g25.c2201 (neg2 b416) (neg2 b59)

theorem d9730 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 6 ∨ v 422 ∨ v 420 ∨ v 421 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b420 : ¬ v 420 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b419 : v 419 := u5x1 h.g25.c2219 b6 b420 b421 b422
  exact u2x2 h.g25.c2210 (neg2 b419) (neg2 b377)

theorem d9732 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 8 ∨ v 426 ∨ v 424 ∨ v 425 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b423 : v 423 := u5x1 h.g25.c2230 b8 b424 b425 b426
  exact u2x2 h.g25.c2221 (neg2 b423) (neg2 b378)

theorem d9733 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 8 ∨ v 426 ∨ v 424 ∨ v 425 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b424 : ¬ v 424 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b423 : v 423 := u5x1 h.g25.c2230 b8 b424 b425 b426
  exact u2x2 h.g25.c2220 (neg2 b423) b376

theorem d9734 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 10 ∨ v 430 ∨ v 428 ∨ v 429 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b427 : v 427 := u5x1 h.g25.c2241 b10 b428 b429 b430
  exact u2x2 h.g25.c2232 (neg2 b427) (neg2 b379)

theorem d9735 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 10 ∨ v 430 ∨ v 428 ∨ v 429 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b428 : ¬ v 428 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b427 : v 427 := u5x1 h.g25.c2241 b10 b428 b429 b430
  exact u2x2 h.g25.c2231 (neg2 b427) b376

theorem d9736 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 12 ∨ v 434 ∨ v 432 ∨ v 433 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b432 : ¬ v 432 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b431 : v 431 := u5x1 h.g25.c2252 b12 b432 b433 b434
  exact u2x2 h.g25.c2243 (neg2 b431) (neg2 b380)

theorem d9737 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 12 ∨ v 434 ∨ v 432 ∨ v 433 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b432 : ¬ v 432 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b431 : v 431 := u5x1 h.g25.c2252 b12 b432 b433 b434
  exact u2x2 h.g25.c2242 (neg2 b431) b376

theorem d9738 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 438 ∨ v 14 ∨ v 436 ∨ v 437 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b436 : ¬ v 436 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b437 : ¬ v 437 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b435 : v 435 := u5x1 h.g25.c2263 b14 b436 b437 b438
  exact u2x2 h.g25.c2254 (neg2 b435) (neg2 b381)

theorem d9740 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 442 ∨ v 16 ∨ v 440 ∨ v 441 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b442 : ¬ v 442 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b439 : v 439 := u5x1 h.g26.c2274 b16 b440 b441 b442
  exact u2x2 h.g25.c2265 (neg2 b439) (neg2 b382)

theorem d9741 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 442 ∨ v 16 ∨ v 440 ∨ v 441 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b442 : ¬ v 442 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b440 : ¬ v 440 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b441 : ¬ v 441 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b439 : v 439 := u5x1 h.g26.c2274 b16 b440 b441 b442
  exact u2x2 h.g25.c2264 (neg2 b439) b376

theorem d9742 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 449 ∨ v 450 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inl z))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b448 : v 448 := u4x2 (d8426 v h) b449 b450 b17
  exact u2x2 h.g26.c2326 (neg2 b448) b61

theorem d9743 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 449 ∨ v 450 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b449 : ¬ v 449 := fun z => rejected (Or.inr (Or.inl z))
  have b450 : ¬ v 450 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b448 : v 448 := u4x2 (d8426 v h) b449 b450 b17
  exact u2x2 h.g26.c2327 (neg2 b448) (neg2 b59)

theorem d9744 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 453 ∨ v 452 ∨ v 18 ∨ v 454 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b453 : ¬ v 453 := fun z => rejected (Or.inr (Or.inl z))
  have b452 : ¬ v 452 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b454 : ¬ v 454 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b451 : v 451 := u5x1 h.g26.c2345 b18 b452 b453 b454
  exact u2x2 h.g26.c2336 (neg2 b451) (neg2 b376)

theorem d9746 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 20 ∨ v 457 ∨ v 456 ∨ v 458 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b456 : ¬ v 456 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b455 : v 455 := u5x1 h.g27.c2356 b20 b456 b457 b458
  exact u2x2 h.g26.c2347 (neg2 b455) (neg2 b378)

theorem d9747 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 20 ∨ v 457 ∨ v 456 ∨ v 458 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b457 : ¬ v 457 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b456 : ¬ v 456 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b458 : ¬ v 458 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b455 : v 455 := u5x1 h.g27.c2356 b20 b456 b457 b458
  exact u2x2 h.g26.c2346 (neg2 b455) b377

theorem d9748 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 21 ∨ v 461 ∨ v 460 ∨ v 462 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b461 : ¬ v 461 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b459 : v 459 := u5x1 h.g27.c2367 b21 b460 b461 b462
  exact u2x2 h.g27.c2358 (neg2 b459) (neg2 b379)

theorem d9749 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 21 ∨ v 461 ∨ v 460 ∨ v 462 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b461 : ¬ v 461 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b460 : ¬ v 460 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b462 : ¬ v 462 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b459 : v 459 := u5x1 h.g27.c2367 b21 b460 b461 b462
  exact u2x2 h.g27.c2357 (neg2 b459) b377

theorem d9750 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 22 ∨ v 466 ∨ v 464 ∨ v 465 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b464 : ¬ v 464 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b463 : v 463 := u5x1 h.g27.c2378 b22 b464 b465 b466
  exact u2x2 h.g27.c2369 (neg2 b463) (neg2 b380)

theorem d9751 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 22 ∨ v 466 ∨ v 464 ∨ v 465 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b466 : ¬ v 466 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b464 : ¬ v 464 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b465 : ¬ v 465 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b463 : v 463 := u5x1 h.g27.c2378 b22 b464 b465 b466
  exact u2x2 h.g27.c2368 (neg2 b463) b377

theorem d9752 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 23 ∨ v 470 ∨ v 468 ∨ v 469 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b468 : ¬ v 468 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b469 : ¬ v 469 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b467 : v 467 := u5x1 h.g27.c2389 b23 b468 b469 b470
  exact u2x2 h.g27.c2380 (neg2 b467) (neg2 b381)

theorem d9753 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 23 ∨ v 470 ∨ v 468 ∨ v 469 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b468 : ¬ v 468 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b469 : ¬ v 469 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b467 : v 467 := u5x1 h.g27.c2389 b23 b468 b469 b470
  exact u2x2 h.g27.c2379 (neg2 b467) b377

theorem d9754 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 24 ∨ v 473 ∨ v 472 ∨ v 474 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b473 : ¬ v 473 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b472 : ¬ v 472 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b471 : v 471 := u5x1 h.g27.c2400 b24 b472 b473 b474
  exact u2x2 h.g27.c2391 (neg2 b471) (neg2 b382)

theorem d9755 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 24 ∨ v 473 ∨ v 472 ∨ v 474 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b473 : ¬ v 473 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b472 : ¬ v 472 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b474 : ¬ v 474 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b471 : v 471 := u5x1 h.g27.c2400 b24 b472 b473 b474
  exact u2x2 h.g27.c2390 (neg2 b471) b377

theorem d9756 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 25 ∨ v 481 ∨ v 482 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b480 : v 480 := u4x1 (d8421 v h) b481 b25 b482
  exact u2x2 h.g28.c2452 (neg2 b480) b62

theorem d9757 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 25 ∨ v 481 ∨ v 482 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b481 : ¬ v 481 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b480 : v 480 := u4x1 (d8421 v h) b481 b25 b482
  exact u2x2 h.g28.c2453 (neg2 b480) (neg2 b59)

theorem d9758 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 485 ∨ v 26 ∨ v 484 ∨ v 486 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b483 : v 483 := u5x1 h.g28.c2471 b26 b484 b485 b486
  exact u2x2 h.g28.c2462 (neg2 b483) (neg2 b376)

theorem d9759 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 485 ∨ v 26 ∨ v 484 ∨ v 486 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b485 : ¬ v 485 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b484 : ¬ v 484 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b483 : v 483 := u5x1 h.g28.c2471 b26 b484 b485 b486
  exact u2x2 h.g28.c2461 (neg2 b483) b378

theorem d9760 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 490 ∨ v 27 ∨ v 488 ∨ v 489 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b487 : v 487 := u5x1 h.g28.c2482 b27 b488 b489 b490
  exact u2x2 h.g28.c2473 (neg2 b487) (neg2 b377)

theorem d9761 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 490 ∨ v 27 ∨ v 488 ∨ v 489 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b488 : ¬ v 488 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b489 : ¬ v 489 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b487 : v 487 := u5x1 h.g28.c2482 b27 b488 b489 b490
  exact u2x2 h.g28.c2472 (neg2 b487) b378

theorem d9762 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 493 ∨ v 494 ∨ v 492 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inl z))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b492 : ¬ v 492 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b491 : v 491 := u5x1 h.g28.c2493 b29 b492 b493 b494
  exact u2x2 h.g28.c2484 (neg2 b491) (neg2 b379)

theorem d9763 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 493 ∨ v 494 ∨ v 492 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b493 : ¬ v 493 := fun z => rejected (Or.inr (Or.inl z))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b492 : ¬ v 492 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b491 : v 491 := u5x1 h.g28.c2493 b29 b492 b493 b494
  exact u2x2 h.g28.c2483 (neg2 b491) b378

theorem d9764 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 30 ∨ v 497 ∨ v 496 ∨ v 498 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b496 : ¬ v 496 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b495 : v 495 := u5x1 h.g28.c2504 b30 b496 b497 b498
  exact u2x2 h.g28.c2495 (neg2 b495) (neg2 b380)

theorem d9765 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 30 ∨ v 497 ∨ v 496 ∨ v 498 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b497 : ¬ v 497 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b496 : ¬ v 496 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b498 : ¬ v 498 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b495 : v 495 := u5x1 h.g28.c2504 b30 b496 b497 b498
  exact u2x2 h.g28.c2494 (neg2 b495) b378

theorem d9766 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 502 ∨ v 31 ∨ v 500 ∨ v 501 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b502 : ¬ v 502 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b500 : ¬ v 500 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b501 : ¬ v 501 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b499 : v 499 := u5x1 h.g29.c2515 b31 b500 b501 b502
  exact u2x2 h.g28.c2506 (neg2 b499) (neg2 b381)

theorem d9768 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 32 ∨ v 505 ∨ v 504 ∨ v 506 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b505 : ¬ v 505 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b504 : ¬ v 504 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b503 : v 503 := u5x1 h.g29.c2526 b32 b504 b505 b506
  exact u2x2 h.g29.c2517 (neg2 b503) (neg2 b382)

theorem d9769 (v : Nat → Prop) (h : Inputs v) : v 378 ∨ v 32 ∨ v 505 ∨ v 504 ∨ v 506 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : ¬ v 378 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b505 : ¬ v 505 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b504 : ¬ v 504 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b506 : ¬ v 506 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b503 : v 503 := u5x1 h.g29.c2526 b32 b504 b505 b506
  exact u2x2 h.g29.c2516 (neg2 b503) b378

theorem d9770 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 513 ∨ v 514 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inl z))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b512 : v 512 := u4x0 (d8441 v h) b513 b33 b514
  exact u2x2 h.g29.c2578 (neg2 b512) b63

theorem d9771 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 513 ∨ v 514 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inl z))
  have b514 : ¬ v 514 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b512 : v 512 := u4x0 (d8441 v h) b513 b33 b514
  exact u2x2 h.g29.c2579 (neg2 b512) (neg2 b59)

theorem d9772 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 34 ∨ v 517 ∨ v 516 ∨ v 518 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b516 : ¬ v 516 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b515 : v 515 := u5x1 h.g30.c2597 b34 b516 b517 b518
  exact u2x2 h.g29.c2588 (neg2 b515) (neg2 b376)

theorem d9773 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 34 ∨ v 517 ∨ v 516 ∨ v 518 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b516 : ¬ v 516 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b515 : v 515 := u5x1 h.g30.c2597 b34 b516 b517 b518
  exact u2x2 h.g29.c2587 (neg2 b515) b379

theorem d9774 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 35 ∨ v 522 ∨ v 520 ∨ v 521 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b520 : ¬ v 520 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b519 : v 519 := u5x1 h.g30.c2608 b35 b520 b521 b522
  exact u2x2 h.g30.c2599 (neg2 b519) (neg2 b377)

theorem d9775 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 35 ∨ v 522 ∨ v 520 ∨ v 521 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b522 : ¬ v 522 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b520 : ¬ v 520 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b519 : v 519 := u5x1 h.g30.c2608 b35 b520 b521 b522
  exact u2x2 h.g30.c2598 (neg2 b519) b379

theorem d9776 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 36 ∨ v 526 ∨ v 524 ∨ v 525 := by
  apply Classical.byContradiction
  intro rejected
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b523 : v 523 := u5x1 h.g30.c2619 b36 b524 b525 b526
  exact u2x2 h.g30.c2610 (neg2 b523) (neg2 b378)

theorem d9777 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 36 ∨ v 526 ∨ v 524 ∨ v 525 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b526 : ¬ v 526 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b524 : ¬ v 524 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b525 : ¬ v 525 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b523 : v 523 := u5x1 h.g30.c2619 b36 b524 b525 b526
  exact u2x2 h.g30.c2609 (neg2 b523) b379

theorem d9778 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 38 ∨ v 529 ∨ v 528 ∨ v 530 := by
  apply Classical.byContradiction
  intro rejected
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b528 : ¬ v 528 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b527 : v 527 := u5x1 h.g30.c2630 b38 b528 b529 b530
  exact u2x2 h.g30.c2621 (neg2 b527) (neg2 b380)

theorem d9779 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 38 ∨ v 529 ∨ v 528 ∨ v 530 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b529 : ¬ v 529 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b528 : ¬ v 528 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b530 : ¬ v 530 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b527 : v 527 := u5x1 h.g30.c2630 b38 b528 b529 b530
  exact u2x2 h.g30.c2620 (neg2 b527) b379

theorem d9780 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 39 ∨ v 534 ∨ v 532 ∨ v 533 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b532 : ¬ v 532 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b531 : v 531 := u5x1 h.g30.c2641 b39 b532 b533 b534
  exact u2x2 h.g30.c2632 (neg2 b531) (neg2 b381)

theorem d9781 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 39 ∨ v 534 ∨ v 532 ∨ v 533 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b534 : ¬ v 534 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b532 : ¬ v 532 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b533 : ¬ v 533 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b531 : v 531 := u5x1 h.g30.c2641 b39 b532 b533 b534
  exact u2x2 h.g30.c2631 (neg2 b531) b379

theorem d9782 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 40 ∨ v 538 ∨ v 536 ∨ v 537 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b536 : ¬ v 536 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b537 : ¬ v 537 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b535 : v 535 := u5x1 h.g30.c2652 b40 b536 b537 b538
  exact u2x2 h.g30.c2643 (neg2 b535) (neg2 b382)

theorem d9783 (v : Nat → Prop) (h : Inputs v) : v 379 ∨ v 40 ∨ v 538 ∨ v 536 ∨ v 537 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : ¬ v 379 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b538 : ¬ v 538 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b536 : ¬ v 536 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b537 : ¬ v 537 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b535 : v 535 := u5x1 h.g30.c2652 b40 b536 b537 b538
  exact u2x2 h.g30.c2642 (neg2 b535) b379

theorem d9784 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 72 ∨ v 109 ∨ v 108 ∨ v 3 ∨ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : v 106 := u6x4 (d9654 v h) (neg2 b72) b109 b108 b3 b107
  exact u2x2 h.g7.c645 (neg2 b106) b58

theorem d9785 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 72 ∨ v 109 ∨ v 108 ∨ v 3 ∨ v 107 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : v 106 := u6x4 (d9654 v h) (neg2 b72) b109 b108 b3 b107
  exact u2x2 h.g7.c646 (neg2 b106) (neg2 b78)

theorem d9788 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 73 ∨ v 114 ∨ v 113 ∨ v 17 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b111 : v 111 := u6x3 (d9656 v h) (neg2 b73) b114 b113 b17 b112
  exact u2x2 h.g7.c659 (neg2 b111) b58

theorem d9789 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 73 ∨ v 114 ∨ v 113 ∨ v 17 ∨ v 112 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b111 : v 111 := u6x3 (d9656 v h) (neg2 b73) b114 b113 b17 b112
  exact u2x2 h.g7.c660 (neg2 b111) (neg2 b79)

theorem d9792 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 74 ∨ v 119 ∨ v 117 ∨ v 25 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : v 116 := u6x3 (d9658 v h) (neg2 b74) b119 b117 b25 b118
  exact u2x2 h.g7.c674 (neg2 b116) (neg2 b80)

theorem d9793 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 74 ∨ v 119 ∨ v 117 ∨ v 25 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b117 : ¬ v 117 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : v 116 := u6x3 (d9658 v h) (neg2 b74) b119 b117 b25 b118
  exact u2x2 h.g7.c673 (neg2 b116) b58

theorem d9796 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 75 ∨ v 124 ∨ v 33 ∨ v 123 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b121 : v 121 := u6x5 (d9660 v h) (neg2 b75) b124 b33 b123 b122
  exact u2x2 h.g8.c687 (neg2 b121) b58

theorem d9797 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 75 ∨ v 124 ∨ v 33 ∨ v 123 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b121 : v 121 := u6x5 (d9660 v h) (neg2 b75) b124 b33 b123 b122
  exact u2x2 h.g8.c688 (neg2 b121) (neg2 b81)

theorem d9800 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 76 ∨ v 127 ∨ v 128 ∨ v 129 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b126 : v 126 := u6x3 (d9662 v h) (neg2 b76) b127 b128 b129 b41
  exact u2x2 h.g8.c701 (neg2 b126) b58

theorem d9804 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 77 ∨ v 132 ∨ v 133 ∨ v 49 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b131 : v 131 := u6x3 (d9664 v h) (neg2 b77) b132 b133 b49 b134
  exact u2x2 h.g8.c715 (neg2 b131) b58

theorem d9805 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 77 ∨ v 132 ∨ v 133 ∨ v 49 ∨ v 134 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b131 : v 131 := u6x3 (d9664 v h) (neg2 b77) b132 b133 b49 b134
  exact u2x2 h.g8.c716 (neg2 b131) (neg2 b83)

theorem d9808 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 57 ∨ v 144 ∨ v 143 ∨ v 2 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b141 : v 141 := u6x3 (d9666 v h) (neg2 b57) b144 b143 b2 b142
  exact u2x2 h.g9.c783 (neg2 b141) b78

theorem d9809 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 57 ∨ v 144 ∨ v 143 ∨ v 2 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b141 : v 141 := u6x3 (d9666 v h) (neg2 b57) b144 b143 b2 b142
  exact u2x2 h.g9.c784 (neg2 b141) (neg2 b58)

theorem d9811 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 72 ∨ v 144 ∨ v 143 ∨ v 2 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b141 : v 141 := u6x3 (d9667 v h) b72 b144 b143 b2 b142
  exact u2x2 h.g9.c784 (neg2 b141) (neg2 b58)

theorem d9812 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 73 ∨ v 149 ∨ v 147 ∨ v 148 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b146 : v 146 := u6x2 (d9668 v h) (neg2 b73) b149 b147 b148 b18
  exact u2x2 h.g9.c797 (neg2 b146) b78

theorem d9813 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 73 ∨ v 149 ∨ v 147 ∨ v 148 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b146 : v 146 := u6x2 (d9668 v h) (neg2 b73) b149 b147 b148 b18
  exact u2x2 h.g9.c798 (neg2 b146) (neg2 b79)

theorem d9816 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 74 ∨ v 154 ∨ v 153 ∨ v 152 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b151 : v 151 := u6x2 (d9670 v h) (neg2 b74) b154 b153 b152 b26
  exact u2x2 h.g9.c812 (neg2 b151) (neg2 b80)

theorem d9817 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 74 ∨ v 154 ∨ v 153 ∨ v 152 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b151 : v 151 := u6x2 (d9670 v h) (neg2 b74) b154 b153 b152 b26
  exact u2x2 h.g9.c811 (neg2 b151) b78

theorem d9820 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 75 ∨ v 158 ∨ v 159 ∨ v 157 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b156 : v 156 := u6x3 (d9672 v h) (neg2 b75) b158 b159 b157 b34
  exact u2x2 h.g9.c825 (neg2 b156) b78

theorem d9821 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 75 ∨ v 158 ∨ v 159 ∨ v 157 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b156 : v 156 := u6x3 (d9672 v h) (neg2 b75) b158 b159 b157 b34
  exact u2x2 h.g9.c826 (neg2 b156) (neg2 b81)

theorem d9824 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 76 ∨ v 163 ∨ v 162 ∨ v 42 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b161 : v 161 := u6x3 (d9674 v h) (neg2 b76) b163 b162 b42 b164
  exact u2x2 h.g9.c839 (neg2 b161) b78

theorem d9825 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 76 ∨ v 163 ∨ v 162 ∨ v 42 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b161 : v 161 := u6x3 (d9674 v h) (neg2 b76) b163 b162 b42 b164
  exact u2x2 h.g9.c840 (neg2 b161) (neg2 b82)

theorem d9827 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 72 ∨ v 163 ∨ v 162 ∨ v 42 ∨ v 164 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b161 : v 161 := u6x3 (d9675 v h) b72 b163 b162 b42 b164
  exact u2x2 h.g9.c840 (neg2 b161) (neg2 b82)

theorem d9828 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 77 ∨ v 168 ∨ v 169 ∨ v 167 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b166 : v 166 := u6x2 (d9676 v h) (neg2 b77) b168 b169 b167 b50
  exact u2x2 h.g9.c853 (neg2 b166) b78

theorem d9832 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 57 ∨ v 179 ∨ v 177 ∨ v 5 ∨ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b176 : v 176 := u6x4 (d9678 v h) (neg2 b57) b179 b177 b5 b178
  exact u2x2 h.g10.c921 (neg2 b176) b79

theorem d9833 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 57 ∨ v 179 ∨ v 177 ∨ v 5 ∨ v 178 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b176 : v 176 := u6x4 (d9678 v h) (neg2 b57) b179 b177 b5 b178
  exact u2x2 h.g10.c922 (neg2 b176) (neg2 b58)

theorem d9836 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 72 ∨ v 184 ∨ v 183 ∨ v 182 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b181 : v 181 := u6x3 (d9680 v h) (neg2 b72) b184 b183 b182 b6
  exact u2x2 h.g10.c935 (neg2 b181) b79

theorem d9837 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 72 ∨ v 184 ∨ v 183 ∨ v 182 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b181 : v 181 := u6x3 (d9680 v h) (neg2 b72) b184 b183 b182 b6
  exact u2x2 h.g10.c936 (neg2 b181) (neg2 b78)

theorem d9841 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 74 ∨ v 189 ∨ v 188 ∨ v 187 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b186 : v 186 := u6x2 (d9682 v h) (neg2 b74) b189 b188 b187 b27
  exact u2x2 h.g11.c949 (neg2 b186) b79

theorem d9844 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 75 ∨ v 193 ∨ v 194 ∨ v 35 ∨ v 192 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b191 : v 191 := u6x3 (d9684 v h) (neg2 b75) b193 b194 b35 b192
  exact u2x2 h.g11.c963 (neg2 b191) b79

theorem d9845 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 75 ∨ v 193 ∨ v 194 ∨ v 35 ∨ v 192 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b191 : v 191 := u6x3 (d9684 v h) (neg2 b75) b193 b194 b35 b192
  exact u2x2 h.g11.c964 (neg2 b191) (neg2 b81)

theorem d9848 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 76 ∨ v 198 ∨ v 199 ∨ v 197 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b196 : v 196 := u6x2 (d9686 v h) (neg2 b76) b198 b199 b197 b43
  exact u2x2 h.g11.c977 (neg2 b196) b79

theorem d9852 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 77 ∨ v 203 ∨ v 204 ∨ v 202 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b201 : v 201 := u6x2 (d9688 v h) (neg2 b77) b203 b204 b202 b51
  exact u2x2 h.g11.c991 (neg2 b201) b79

theorem d9856 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 57 ∨ v 7 ∨ v 213 ∨ v 212 ∨ v 214 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b211 : v 211 := u6x3 (d9690 v h) (neg2 b57) b7 b213 b212 b214
  exact u2x2 h.g12.c1059 (neg2 b211) b80

theorem d9857 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 57 ∨ v 7 ∨ v 213 ∨ v 212 ∨ v 214 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b211 : v 211 := u6x3 (d9690 v h) (neg2 b57) b7 b213 b212 b214
  exact u2x2 h.g12.c1060 (neg2 b211) (neg2 b58)

theorem d9860 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 72 ∨ v 218 ∨ v 219 ∨ v 8 ∨ v 217 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b216 : v 216 := u6x3 (d9692 v h) (neg2 b72) b218 b219 b8 b217
  exact u2x2 h.g12.c1073 (neg2 b216) b80

theorem d9861 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 72 ∨ v 218 ∨ v 219 ∨ v 8 ∨ v 217 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b216 : v 216 := u6x3 (d9692 v h) (neg2 b72) b218 b219 b8 b217
  exact u2x2 h.g12.c1074 (neg2 b216) (neg2 b78)

theorem d9864 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 73 ∨ v 224 ∨ v 223 ∨ v 20 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : v 221 := u6x3 (d9694 v h) (neg2 b73) b224 b223 b20 b222
  exact u2x2 h.g12.c1087 (neg2 b221) b80

theorem d9865 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 73 ∨ v 224 ∨ v 223 ∨ v 20 ∨ v 222 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b221 : v 221 := u6x3 (d9694 v h) (neg2 b73) b224 b223 b20 b222
  exact u2x2 h.g12.c1088 (neg2 b221) (neg2 b79)

theorem d9868 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 75 ∨ v 36 ∨ v 229 ∨ v 227 ∨ v 228 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b226 : v 226 := u6x2 (d9696 v h) (neg2 b75) b36 b229 b227 b228
  exact u2x2 h.g12.c1101 (neg2 b226) b80

theorem d9872 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 76 ∨ v 233 ∨ v 234 ∨ v 44 ∨ v 232 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b231 : v 231 := u6x3 (d9698 v h) (neg2 b76) b233 b234 b44 b232
  exact u2x2 h.g13.c1115 (neg2 b231) b80

theorem d9876 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 77 ∨ v 52 ∨ v 238 ∨ v 237 ∨ v 239 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b236 : v 236 := u6x3 (d9700 v h) (neg2 b77) b52 b238 b237 b239
  exact u2x2 h.g13.c1129 (neg2 b236) b80

theorem d9880 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 57 ∨ v 248 ∨ v 249 ∨ v 9 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b246 : v 246 := u6x3 (d9702 v h) (neg2 b57) b248 b249 b9 b247
  exact u2x2 h.g13.c1197 (neg2 b246) b81

theorem d9881 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 57 ∨ v 248 ∨ v 249 ∨ v 9 ∨ v 247 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b246 : v 246 := u6x3 (d9702 v h) (neg2 b57) b248 b249 b9 b247
  exact u2x2 h.g13.c1198 (neg2 b246) (neg2 b58)

theorem d9884 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 72 ∨ v 254 ∨ v 10 ∨ v 252 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b251 : v 251 := u6x3 (d9704 v h) (neg2 b72) b254 b10 b252 b253
  exact u2x2 h.g14.c1211 (neg2 b251) b81

theorem d9885 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 72 ∨ v 254 ∨ v 10 ∨ v 252 ∨ v 253 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b251 : v 251 := u6x3 (d9704 v h) (neg2 b72) b254 b10 b252 b253
  exact u2x2 h.g14.c1212 (neg2 b251) (neg2 b78)

theorem d9888 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 73 ∨ v 259 ∨ v 21 ∨ v 257 ∨ v 258 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b256 : v 256 := u6x3 (d9706 v h) (neg2 b73) b259 b21 b257 b258
  exact u2x2 h.g14.c1225 (neg2 b256) b81

theorem d9889 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 73 ∨ v 259 ∨ v 21 ∨ v 257 ∨ v 258 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b256 : v 256 := u6x3 (d9706 v h) (neg2 b73) b259 b21 b257 b258
  exact u2x2 h.g14.c1226 (neg2 b256) (neg2 b79)

theorem d9892 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 74 ∨ v 264 ∨ v 262 ∨ v 29 ∨ v 263 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b264 : ¬ v 264 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : v 261 := u6x3 (d9708 v h) (neg2 b74) b264 b262 b29 b263
  exact u2x2 h.g14.c1240 (neg2 b261) (neg2 b80)

theorem d9893 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 74 ∨ v 264 ∨ v 262 ∨ v 29 ∨ v 263 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b264 : ¬ v 264 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : v 261 := u6x3 (d9708 v h) (neg2 b74) b264 b262 b29 b263
  exact u2x2 h.g14.c1239 (neg2 b261) b81

theorem d9896 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 76 ∨ v 268 ∨ v 267 ∨ v 45 ∨ v 269 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b268 : ¬ v 268 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b266 : v 266 := u6x3 (d9710 v h) (neg2 b76) b268 b267 b45 b269
  exact u2x2 h.g14.c1253 (neg2 b266) b81

theorem d9900 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ ¬ v 77 ∨ v 273 ∨ v 272 ∨ v 53 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b271 : v 271 := u6x3 (d9712 v h) (neg2 b77) b273 b272 b53 b274
  exact u2x2 h.g14.c1267 (neg2 b271) b81

theorem d9904 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 377 ∨ v 6 ∨ v 422 ∨ v 421 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b420 : v 420 := u5x3 (d9730 v h) (neg2 b377) b6 b422 b421
  exact u2x2 h.g25.c2211 (neg2 b420) b60

theorem d9905 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 377 ∨ v 6 ∨ v 422 ∨ v 421 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b422 : ¬ v 422 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b421 : ¬ v 421 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b420 : v 420 := u5x3 (d9730 v h) (neg2 b377) b6 b422 b421
  exact u2x2 h.g25.c2212 (neg2 b420) (neg2 b61)

theorem d9908 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 378 ∨ v 8 ∨ v 426 ∨ v 425 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b424 : v 424 := u5x3 (d9732 v h) (neg2 b378) b8 b426 b425
  exact u2x2 h.g25.c2222 (neg2 b424) b60

theorem d9909 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 378 ∨ v 8 ∨ v 426 ∨ v 425 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b424 : v 424 := u5x3 (d9732 v h) (neg2 b378) b8 b426 b425
  exact u2x2 h.g25.c2223 (neg2 b424) (neg2 b62)

theorem d9911 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 376 ∨ v 8 ∨ v 426 ∨ v 425 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b426 : ¬ v 426 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b425 : ¬ v 425 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b424 : v 424 := u5x3 (d9733 v h) b376 b8 b426 b425
  exact u2x2 h.g25.c2223 (neg2 b424) (neg2 b62)

theorem d9912 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 379 ∨ v 10 ∨ v 430 ∨ v 429 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b428 : v 428 := u5x3 (d9734 v h) (neg2 b379) b10 b430 b429
  exact u2x2 h.g25.c2233 (neg2 b428) b60

end Cached8101.AsymSevenEight
