import PEqualNP.Research.L_meta_8101.L_meta_8101_AnchorRup00

namespace Cached8101.SixAnchor

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d962 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u2x0 (d834 v h) b45
  have b20 : ¬ v 20 := u3x2 (d836 v h) (neg2 b5) (neg2 b2)
  have b23 : v 23 := u2x1 (d929 v h) b20
  have b29 : ¬ v 29 := u3x0 (d961 v h) (neg2 b23) (neg2 b36)
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b30 : ¬ v 30 := u3x1 (d959 v h) (neg2 b26) b45
  have b27 : ¬ v 27 := u4x3 h.g0.c51 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u2x2 (d932 v h) b27 b30

theorem d963 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr z)
  have b5 : v 5 := u2x0 (d912 v h) (neg2 b46)
  have b2 : ¬ v 2 := u3x0 (d962 v h) (neg2 b5) b45
  have b44 : ¬ v 44 := u3x1 h.g1.c320 b2 (neg2 b46)
  have b9 : v 9 := u3x1 h.g1.c323 b2 (neg2 b46)
  have b19 : v 19 := u2x0 (d925 v h) b44
  have b23 : ¬ v 23 := u3x2 (d838 v h) (neg2 b9) (neg2 b5)
  have b33 : ¬ v 33 := u3x2 (d842 v h) (neg2 b9) (neg2 b5)
  have b20 : v 20 := u2x0 (d929 v h) b23
  have b48 : v 48 := u2x1 (d933 v h) b33
  have b13 : v 13 := u3x0 h.g2.c371 b44 (neg2 b48)
  have b14 : ¬ v 14 := u4x1 h.g0.c166 (neg2 b13) (neg2 b19) (neg2 b20)
  have b17 : v 17 := u3x1 h.g2.c386 b14 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 (d945 v h) (neg2 b17) (neg2 b13) b44
  have b26 : v 26 := u3x0 h.g2.c439 b29 b45
  have b30 : ¬ v 30 := u3x1 (d959 v h) (neg2 b26) b45
  have b27 : ¬ v 27 := u3x0 (d878 v h) (neg2 b26) (neg2 b20)
  exact u2x2 (d932 v h) b27 b30

theorem d964 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr z)
  have b38 : v 38 := u2x0 (d937 v h) b45
  have b11 : ¬ v 11 := u3x0 (d846 v h) (neg2 b2) (neg2 b38)
  have b5 : ¬ v 5 := u3x1 (d962 v h) (neg2 b2) b45
  exact u2x2 (d913 v h) b5 b11

theorem d965 (v : Nat → Prop) (h : Inputs v) : v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected z
  have b46 : ¬ v 46 := u2x0 (d963 v h) b45
  have b3 : v 3 := u2x0 (d914 v h) b46
  have b37 : v 37 := u2x0 (d936 v h) b46
  have b12 : ¬ v 12 := u3x1 (d859 v h) (neg2 b37) (neg2 b3)
  have b6 : v 6 := u2x1 (d922 v h) b12
  have b19 : ¬ v 19 := u3x2 (d849 v h) (neg2 b6) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d964 v h) b45
  have b44 : v 44 := u2x1 (d925 v h) b19
  exact u3x3 h.g1.c319 b2 (neg2 b44) b45

theorem d967 (v : Nat → Prop) (h : Inputs v) : v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected z
  have b45 : v 45 := u1x0 (d965 v h) 
  exact u2x2 (d923 v h) b8 (neg2 b45)

theorem d968 (v : Nat → Prop) (h : Inputs v) : v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected z
  have b45 : v 45 := u1x0 (d965 v h) 
  exact u2x2 (d915 v h) b3 (neg2 b45)

theorem d969 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected z)
  have b45 : v 45 := u1x0 (d965 v h) 
  exact u2x2 (d820 v h) (neg2 b45) (neg2 b19)

theorem d971 (v : Nat → Prop) (h : Inputs v) : v 44 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected z
  have b19 : ¬ v 19 := u1x0 (d969 v h) 
  exact u2x2 (d925 v h) b19 b44

theorem d973 (v : Nat → Prop) (h : Inputs v) : v 23 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected z
  have b19 : ¬ v 19 := u1x0 (d969 v h) 
  exact u2x2 (d927 v h) b19 b23

theorem d974 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected z)
  have b44 : v 44 := u1x0 (d971 v h) 
  have b45 : v 45 := u1x0 (d965 v h) 
  exact u3x3 (d792 v h) (neg2 b46) (neg2 b45) (neg2 b44)

theorem d975 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected z)
  have b23 : v 23 := u1x0 (d973 v h) 
  exact u2x2 (d887 v h) (neg2 b33) (neg2 b23)

theorem d977 (v : Nat → Prop) (h : Inputs v) : v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected z
  have b46 : ¬ v 46 := u1x0 (d974 v h) 
  exact u2x2 (d936 v h) b37 b46

theorem d980 (v : Nat → Prop) (h : Inputs v) : v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected z
  have b33 : ¬ v 33 := u1x0 (d975 v h) 
  exact u2x2 (d935 v h) b33 b36

theorem d987 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected z)
  have b36 : v 36 := u1x0 (d980 v h) 
  have b23 : v 23 := u1x0 (d973 v h) 
  exact u3x3 (d961 v h) (neg2 b29) (neg2 b23) (neg2 b36)

theorem d991 (v : Nat → Prop) (h : Inputs v) : v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected z
  have b29 : ¬ v 29 := u1x0 (d987 v h) 
  have b46 : ¬ v 46 := u1x0 (d974 v h) 
  exact u3x3 h.g2.c430 b25 b29 b46

theorem d993 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected z)
  have b25 : v 25 := u1x0 (d991 v h) 
  have b3 : v 3 := u1x0 (d968 v h) 
  have b8 : v 8 := u1x0 (d967 v h) 
  exact u4x4 h.g0.c123 (neg2 b3) (neg2 b8) (neg2 b25) (neg2 b28)

theorem d995 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected z)
  have b25 : v 25 := u1x0 (d991 v h) 
  have b37 : v 37 := u1x0 (d977 v h) 
  exact u3x3 (d903 v h) (neg2 b30) (neg2 b25) (neg2 b37)

theorem d999 (v : Nat → Prop) (h : Inputs v) : False := by
  have b28 : ¬ v 28 := u1x0 (d993 v h) 
  have b30 : ¬ v 30 := u1x0 (d995 v h) 
  have b29 : ¬ v 29 := u1x0 (d987 v h) 
  exact u3x3 h.g2.c459 b28 b29 b30

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d999 v h
end Cached8101.SixAnchor
