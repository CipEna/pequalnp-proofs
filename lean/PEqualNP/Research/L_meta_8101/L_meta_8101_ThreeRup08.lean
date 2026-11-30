import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeRup07

namespace Cached8101.ThreeBackup

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d4189 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 49 ∨ v 71 ∨ ¬ v 91 ∨ ¬ v 47 ∨ v 77 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b64 : v 64 := u6x0 (d1709 v h) (neg2 b91) b32 b63 (neg2 b69) (neg2 b29)
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  exact u6x6 (d3541 v h) (neg2 b18) (neg2 b8) (neg2 b47) (neg2 b46) (neg2 b49) (neg2 b64)

theorem d4190 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 54 ∨ ¬ v 52 ∨ ¬ v 91 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b50 : ¬ v 50 := u3x2 (d1832 v h) (neg2 b52) (neg2 b6)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d4191 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 66 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b47 : v 47 := u4x0 (d4186 v h) b45 (neg2 b89) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b29 : ¬ v 29 := u7x0 (d4189 v h) (neg2 b49) b71 (neg2 b91) (neg2 b47) b77 b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b46 : ¬ v 46 := u7x1 (d3402 v h) b31 (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b75 : v 75 := u3x0 h.g8.c1447 b76 b77
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b48 : ¬ v 48 := u5x2 (d4161 v h) (neg2 b49) (neg2 b44) (neg2 b43) (neg2 b8)
  have b30 : ¬ v 30 := u4x0 h.g2.c494 (neg2 b35) (neg2 b44) (neg2 b49)
  have b52 : v 52 := u7x0 (d2872 v h) b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b54 : ¬ v 54 := u4x3 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b52)
  have b6 : ¬ v 6 := u5x0 (d4190 v h) b54 (neg2 b52) (neg2 b91) (neg2 b8)
  exact u3x3 h.g7.c1414 (neg2 b89) (neg2 b61) b6

theorem d4192 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  have b75 : v 75 := u5x1 (d2007 v h) b45 b49 (neg2 b89) b63
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b11 : ¬ v 11 := u3x1 (d1793 v h) (neg2 b44) (neg2 b48)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b14 : ¬ v 14 := u4x1 h.g0.c207 (neg2 b8) (neg2 b32) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b6 : v 6 := u4x0 h.g4.c705 b63 b12 b14
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d4193 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b33 : ¬ v 33 := u4x0 (d4179 v h) b45 (neg2 b89) b63
  have b47 : v 47 := u4x0 (d4186 v h) b45 (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b49 : v 49 := u4x0 (d4192 v h) b45 (neg2 b89) b63
  have b29 : ¬ v 29 := u7x0 (d4189 v h) (neg2 b49) b71 (neg2 b91) (neg2 b47) b77 b63
  have b66 : v 66 := u5x1 (d4191 v h) (neg2 b49) b45 (neg2 b89) b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b46 : ¬ v 46 := u7x1 (d3402 v h) b31 (neg2 b89) (neg2 b91) (neg2 b49) b69 b63
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d4194 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ ¬ v 90 ∨ ¬ v 89 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b77 : v 77 := u5x2 (d4151 v h) (neg2 b90) b47 (neg2 b89) (neg2 b8)
  have b68 : ¬ v 68 := u4x3 (d3811 v h) (neg2 b89) (neg2 b66) b47
  have b6 : ¬ v 6 := u5x4 (d1711 v h) (neg2 b77) b47 b60 (neg2 b89)
  have b43 : v 43 := u4x0 h.g6.c1148 b47 b60 (neg2 b77)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b48 : ¬ v 48 := u4x3 (d3267 v h) (neg2 b43) (neg2 b49) b6
  exact u5x5 (d3182 v h) b47 b68 (neg2 b7) b61 b48

theorem d4195 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 90 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b47 : v 47 := u5x0 (d4194 v h) (neg2 b49) (neg2 b90) (neg2 b89) (neg2 b8)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u5x5 (d1998 v h) b31 (neg2 b89) b35 b69 b63

theorem d4196 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 49 ∨ ¬ v 90 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b77 : v 77 := u5x2 (d4151 v h) (neg2 b90) b47 (neg2 b89) (neg2 b8)
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b48 : v 48 := u4x2 (d3817 v h) b47 (neg2 b7) b49
  have b6 : ¬ v 6 := u5x4 (d1711 v h) (neg2 b77) b47 b60 (neg2 b89)
  have b24 : ¬ v 24 := u4x1 h.g2.c422 (neg2 b22) (neg2 b43) (neg2 b45)
  have b27 : ¬ v 27 := u4x1 h.g2.c425 (neg2 b22) (neg2 b43) (neg2 b48)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b28 : v 28 := u4x3 h.g5.c903 b24 (neg2 b66) b27
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  exact u3x3 (d1812 v h) (neg2 b28) (neg2 b14) (neg2 b22)

theorem d4197 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 90 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b49 : ¬ v 49 := u5x0 (d4195 v h) (neg2 b90) (neg2 b33) (neg2 b89) b63
  have b47 : v 47 := u5x0 (d4196 v h) b49 (neg2 b90) (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b5 : ¬ v 5 := u8x1 (d3184 v h) b54 (neg2 b7) b6 (neg2 b89) (neg2 b66) b63 (neg2 b8)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b68 : ¬ v 68 := u9x8 (d3859 v h) (neg2 b89) (neg2 b47) b62 b49 (neg2 b66) b63 (neg2 b35) (neg2 b33)
  have b59 : v 59 := u6x1 (d1456 v h) b54 b60 b61 b62 (neg2 b66)
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b14 : v 14 := u4x3 h.g3.c702 b6 b63 (neg2 b59)
  have b67 : v 67 := u4x2 h.g7.c1336 b53 b54 b68
  have b52 : v 52 := u7x0 (d2996 v h) b54 b78 (neg2 b14) (neg2 b89) b63 b62
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b24 : ¬ v 24 := u4x1 h.g2.c443 (neg2 b22) (neg2 b50) (neg2 b52)
  exact u4x4 h.g5.c900 b24 (neg2 b66) (neg2 b67) b28

theorem d4198 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b49 : ¬ v 49 := u5x0 (d4195 v h) (neg2 b90) (neg2 b33) (neg2 b89) b63
  have b47 : v 47 := u5x0 (d4196 v h) b49 (neg2 b90) (neg2 b89) b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : v 35 := u5x2 (d1998 v h) b31 (neg2 b89) b69 b63
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b6 : v 6 := u5x0 (d4197 v h) (neg2 b90) (neg2 b33) (neg2 b89) b63
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  have b68 : ¬ v 68 := u3x1 h.g7.c1415 (neg2 b89) b24
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b79 : ¬ v 79 := u4x2 h.g7.c1339 b53 b54 b68
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d4199 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 31 ∨ v 6 ∨ v 66 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b43 : ¬ v 43 := u3x0 (d1830 v h) (neg2 b49) (neg2 b14)
  have b52 : v 52 := u7x1 (d4152 v h) b43 b31 (neg2 b91) b47 (neg2 b89) b63
  exact u8x8 (d4154 v h) b43 b12 b66 (neg2 b52) (neg2 b91) b47 (neg2 b89) b63

theorem d4200 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 6 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 91 ∨ v 75 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b48 : ¬ v 48 := u4x3 (d3267 v h) (neg2 b43) (neg2 b49) b6
  exact u5x5 (d2163 v h) b46 (neg2 b91) b75 b48 b66

theorem d4201 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 66 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u4x0 (d4198 v h) (neg2 b33) (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b43 : ¬ v 43 := u7x0 (d4200 v h) b6 b66 (neg2 b49) (neg2 b91) b75 (neg2 b8)
  have b31 : ¬ v 31 := u8x2 (d4160 v h) b43 b66 (neg2 b91) b47 (neg2 b33) (neg2 b89) b63
  have b12 : v 12 := u9x0 (d4199 v h) b31 b6 b66 b47 (neg2 b49) (neg2 b91) (neg2 b89) b63
  exact u8x8 (d4156 v h) b43 (neg2 b12) b31 (neg2 b91) b47 (neg2 b33) (neg2 b89) b63

theorem d4202 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 47 ∨ ¬ v 91 ∨ ¬ v 45 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  exact u4x4 (d2033 v h) b43 b60 b76 b47

theorem d4203 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u4x0 (d4198 v h) (neg2 b33) (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b6 : ¬ v 6 := u5x0 (d4202 v h) b47 (neg2 b91) (neg2 b45) (neg2 b8)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b66 : v 66 := u7x1 (d4201 v h) b6 b47 (neg2 b49) (neg2 b33) (neg2 b89) b63
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u5x3 (d3712 v h) b47 (neg2 b66) b6 (neg2 b89)
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  have b59 : v 59 := u6x1 (d2014 v h) b47 b61 (neg2 b89) b24 (neg2 b66)
  have b14 : ¬ v 14 := u3x1 (d1812 v h) (neg2 b28) (neg2 b22)
  exact u4x4 h.g3.c702 b6 b63 (neg2 b59) b14

theorem d4204 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u4x0 (d4198 v h) (neg2 b33) (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b47 : v 47 := u5x0 (d4203 v h) (neg2 b49) (neg2 b33) (neg2 b89) b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u7x7 (d4172 v h) b31 b35 (neg2 b91) (neg2 b47) (neg2 b33) (neg2 b89) b63

theorem d4205 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 31 ∨ ¬ v 48 ∨ ¬ v 43 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u4x2 h.g5.c975 b31 b63 b35
  have b69 : v 69 := u5x3 (d1998 v h) b31 (neg2 b89) b35 b63
  have b29 : ¬ v 29 := u4x0 h.g2.c488 (neg2 b34) (neg2 b43) (neg2 b48)
  exact u2x2 (d1875 v h) (neg2 b69) b29

theorem d4206 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 43 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u6x0 (d4205 v h) b31 (neg2 b48) (neg2 b43) (neg2 b89) b63
  have b32 : ¬ v 32 := u4x2 h.g0.c207 (neg2 b8) (neg2 b14) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d1818 v h) (neg2 b14) (neg2 b35)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d4207 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 52 ∨ ¬ v 14 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : ¬ v 80 := u3x1 h.g7.c1419 (neg2 b89) b52
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b56 : v 56 := u5x1 (d2004 v h) b52 (neg2 b89) b63 b78
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : ¬ v 53 := u4x2 h.g1.c270 (neg2 b8) (neg2 b14) (neg2 b56)
  exact u3x3 h.g8.c1436 (neg2 b91) (neg2 b79) b53

theorem d4208 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 43 ∨ ¬ v 91 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u6x0 (d4207 v h) b52 (neg2 b14) (neg2 b91) (neg2 b89) b63
  have b50 : v 50 := u2x1 (d1878 v h) (neg2 b78)
  have b56 : ¬ v 56 := u3x0 (d1836 v h) (neg2 b14) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50)
  exact u4x4 h.g7.c1299 b52 b63 b55 b56

theorem d4209 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b49 : ¬ v 49 := u4x0 (d4204 v h) (neg2 b33) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4198 v h) (neg2 b33) (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b48 : v 48 := u4x2 (d3858 v h) b47 b49 (neg2 b8)
  have b6 : ¬ v 6 := u5x0 (d4202 v h) b47 (neg2 b91) (neg2 b45) (neg2 b8)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b31 : v 31 := u7x0 (d4206 v h) (neg2 b14) (neg2 b48) (neg2 b43) (neg2 b91) (neg2 b89) b63
  have b52 : v 52 := u7x0 (d4208 v h) (neg2 b14) (neg2 b48) (neg2 b43) (neg2 b91) (neg2 b89) b63
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g3.c581 (neg2 b45) (neg2 b48) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g3.c569 (neg2 b43) (neg2 b45) (neg2 b52)
  have b51 : v 51 := u4x0 h.g7.c1288 b54 b55 b61
  have b62 : v 62 := u4x3 h.g6.c1255 b50 b54 b60
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  exact u3x3 h.g7.c1413 (neg2 b89) (neg2 b62) b5

theorem d4210 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 35 ∨ v 71 ∨ ¬ v 91 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b32 : ¬ v 32 := u4x2 h.g0.c207 (neg2 b8) (neg2 b14) (neg2 b35)
  have b29 : ¬ v 29 := u3x2 (d1818 v h) (neg2 b14) (neg2 b35)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u3x3 h.g8.c1445 b69 b70 b71

theorem d4211 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 14 ∨ v 71 ∨ ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 65 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  exact u5x5 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60

theorem d4212 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 6 ∨ ¬ v 47 ∨ ¬ v 67 ∨ ¬ v 45 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b24 : v 24 := u4x0 h.g4.c890 b63 (neg2 b67) (neg2 b68)
  exact u6x6 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b45) (neg2 b6) b60 (neg2 b68)

theorem d4213 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4198 v h) (neg2 b33) (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b47 : v 47 := u4x0 (d4209 v h) (neg2 b33) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u7x1 (d4172 v h) b31 (neg2 b91) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b14 : ¬ v 14 := u5x0 (d4210 v h) (neg2 b35) b71 (neg2 b91) (neg2 b8)
  have b6 : v 6 := u7x0 (d4211 v h) b14 b71 (neg2 b91) (neg2 b33) (neg2 b65) (neg2 b8)
  have b68 : ¬ v 68 := u6x0 (d4212 v h) (neg2 b6) (neg2 b47) (neg2 b67) (neg2 b45) b63
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b49 : ¬ v 49 := u4x0 (d4204 v h) (neg2 b33) (neg2 b89) b63
  have b48 : v 48 := u4x2 h.g6.c1218 b46 b66 b49
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b32 : v 32 := u4x0 h.g5.c1000 b66 b34 b68
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b50 : v 50 := u9x0 (d4052 v h) (neg2 b45) (neg2 b47) (neg2 b32) (neg2 b35) (neg2 b89) (neg2 b33) (neg2 b91) b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  have b55 : v 55 := u4x2 h.g7.c1324 b53 b66 b68
  have b78 : v 78 := u7x1 (d2872 v h) b52 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b11 : ¬ v 11 := u3x1 (d1799 v h) (neg2 b51) (neg2 b55)
  have b13 : v 13 := u4x0 (d2561 v h) (neg2 b6) (neg2 b8) b11
  have b7 : v 7 := u3x2 (d1852 v h) b68 b11
  exact u7x7 (d3006 v h) b69 b31 (neg2 b91) (neg2 b89) (neg2 b13) b63 (neg2 b7)

theorem d4214 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b90 : ¬ v 90 := u4x0 (d4198 v h) (neg2 b33) (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b47 : v 47 := u4x0 (d4209 v h) (neg2 b33) (neg2 b89) b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u7x1 (d4172 v h) b31 (neg2 b91) (neg2 b47) (neg2 b33) (neg2 b89) b63
  have b14 : ¬ v 14 := u5x0 (d4210 v h) (neg2 b35) b71 (neg2 b91) (neg2 b8)
  have b6 : v 6 := u7x0 (d4211 v h) b14 b71 (neg2 b91) (neg2 b33) (neg2 b65) (neg2 b8)
  have b66 : v 66 := u4x0 (d4213 v h) (neg2 b33) (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b54 : ¬ v 54 := u8x0 (d2008 v h) (neg2 b45) (neg2 b47) (neg2 b33) (neg2 b89) (neg2 b35) b63 b78
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b52 : ¬ v 52 := u5x2 (d4190 v h) (neg2 b6) b54 (neg2 b91) (neg2 b8)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  exact u7x7 (d2872 v h) b52 b78 (neg2 b32) (neg2 b35) (neg2 b91) (neg2 b89) b63

theorem d4215 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 49 ∨ v 47 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b6 : ¬ v 6 := u5x0 (d4202 v h) b47 (neg2 b91) (neg2 b45) (neg2 b8)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b43 : ¬ v 43 := u7x0 (d4200 v h) b6 b66 (neg2 b49) (neg2 b91) b75 (neg2 b8)
  have b12 : v 12 := u9x0 (d4199 v h) b31 b6 b66 b47 (neg2 b49) (neg2 b91) (neg2 b89) b63
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b29 : ¬ v 29 := u5x1 (d2215 v h) (neg2 b12) (neg2 b30) (neg2 b91) b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u7x7 (d3402 v h) b31 (neg2 b46) (neg2 b89) (neg2 b91) (neg2 b49) b69 b63

theorem d4216 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 47 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b6 : ¬ v 6 := u5x0 (d4202 v h) b47 (neg2 b91) (neg2 b45) (neg2 b8)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b24 : ¬ v 24 := u5x3 (d3712 v h) b47 (neg2 b66) b6 (neg2 b89)
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b28 : v 28 := u4x3 h.g4.c891 b24 b63 (neg2 b67)
  exact u4x4 h.g1.c389 (neg2 b23) (neg2 b28) (neg2 b30) (neg2 b35)

theorem d4217 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b6 : ¬ v 6 := u5x0 (d4202 v h) b47 (neg2 b91) (neg2 b45) (neg2 b8)
  have b66 : ¬ v 66 := u4x0 (d4216 v h) b47 (neg2 b89) b63
  have b49 : ¬ v 49 := u5x1 (d4215 v h) b66 b47 (neg2 b89) b63
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b48 : v 48 := u4x2 (d3858 v h) b47 b49 (neg2 b8)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : ¬ v 14 := u7x1 (d4206 v h) b31 (neg2 b48) (neg2 b43) (neg2 b91) (neg2 b89) b63
  exact u4x4 h.g4.c705 b6 b63 b12 b14

theorem d4218 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 66 ∨ ¬ v 49 ∨ ¬ v 30 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u3x0 (d4217 v h) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b46 : ¬ v 46 := u4x2 h.g1.c249 (neg2 b8) (neg2 b14) (neg2 b49)
  have b35 : ¬ v 35 := u5x1 (d4210 v h) (neg2 b14) b71 (neg2 b91) (neg2 b8)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b29 : v 29 := u4x0 h.g5.c933 b33 b60 b35
  have b34 : v 34 := u4x2 h.g5.c993 b31 b33 b35
  have b64 : v 64 := u4x2 h.g5.c969 b31 b63 b35
  have b19 : v 19 := u6x1 (d3037 v h) b35 b31 (neg2 b89) (neg2 b65) b63
  have b36 : ¬ v 36 := u5x0 (d2141 v h) (neg2 b34) (neg2 b14) (neg2 b8) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b40 : ¬ v 40 := u7x0 (d4096 v h) (neg2 b19) (neg2 b47) (neg2 b48) (neg2 b49) (neg2 b18) b66
  have b42 : v 42 := u4x3 h.g5.c1041 b36 b40 b60
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  exact u4x4 h.g1.c228 (neg2 b8) (neg2 b14) (neg2 b39) (neg2 b42)

theorem d4219 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 49 ∨ v 6 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b47 : v 47 := u3x0 (d4217 v h) (neg2 b89) b63
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b14 : ¬ v 14 := u6x0 (d4218 v h) b66 (neg2 b49) (neg2 b30) (neg2 b89) b63
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b29 : ¬ v 29 := u5x1 (d2215 v h) (neg2 b12) (neg2 b30) (neg2 b91) b60
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b46 : ¬ v 46 := u6x3 (d3541 v h) (neg2 b18) (neg2 b8) (neg2 b47) (neg2 b49) (neg2 b64)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b11 : ¬ v 11 := u4x1 h.g0.c119 (neg2 b5) (neg2 b45) (neg2 b48)
  have b7 : ¬ v 7 := u6x5 (d3315 v h) (neg2 b32) b33 b6 (neg2 b5) b87
  exact u3x3 (d1854 v h) b7 b11 b13

theorem d4220 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 30 ∨ ¬ v 67 ∨ v 33 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b28 : ¬ v 28 := u4x1 h.g1.c389 (neg2 b23) (neg2 b30) (neg2 b35)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  exact u4x4 h.g5.c900 b24 (neg2 b66) (neg2 b67) b28

theorem d4221 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 6 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b66 : ¬ v 66 := u5x0 (d4220 v h) (neg2 b30) (neg2 b67) b33 (neg2 b89)
  have b47 : v 47 := u3x0 (d4217 v h) (neg2 b89) b63
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b15 : ¬ v 15 := u5x1 (d2200 v h) (neg2 b8) b63 (neg2 b29) (neg2 b91)
  have b12 : ¬ v 12 := u5x0 (d2215 v h) (neg2 b29) (neg2 b30) (neg2 b91) b60
  have b48 : v 48 := u7x3 (d2135 v h) (neg2 b91) (neg2 b8) b75 (neg2 b47) (neg2 b89) (neg2 b29)
  have b72 : ¬ v 72 := u3x0 (d2150 v h) (neg2 b30) (neg2 b29)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b20 : ¬ v 20 := u4x1 h.g1.c355 (neg2 b19) (neg2 b47) (neg2 b48)
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b42 : ¬ v 42 := u4x3 h.g1.c228 (neg2 b8) (neg2 b14) (neg2 b39)
  have b18 : v 18 := u4x0 h.g4.c812 b66 b20 (neg2 b65)
  have b40 : v 40 := u4x1 h.g5.c1041 b36 b60 b42
  exact u4x4 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b39) (neg2 b40)

theorem d4222 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u3x0 (d4217 v h) (neg2 b89) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b66 : ¬ v 66 := u5x0 (d4220 v h) (neg2 b30) (neg2 b67) b33 (neg2 b89)
  have b49 : ¬ v 49 := u5x1 (d4219 v h) b66 b6 (neg2 b89) b63
  have b29 : ¬ v 29 := u4x0 (d4221 v h) b6 (neg2 b89) b63
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b14 : ¬ v 14 := u5x0 (d4210 v h) (neg2 b35) b71 (neg2 b91) (neg2 b8)
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b7 : ¬ v 7 := u6x5 (d3315 v h) (neg2 b32) b33 b6 (neg2 b5) b87
  have b64 : v 64 := u3x1 (d1857 v h) b14 b6
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b48 : ¬ v 48 := u4x3 h.g0.c119 (neg2 b5) (neg2 b11) (neg2 b45)
  have b46 : ¬ v 46 := u6x4 (d2836 v h) (neg2 b18) (neg2 b65) b60 (neg2 b47) (neg2 b8)
  exact u4x4 h.g6.c1218 b46 b66 b48 b49

theorem d4225 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 6 ∨ ¬ v 47 ∨ ¬ v 91 ∨ ¬ v 45 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u4x3 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52)
  exact u5x5 (d4190 v h) (neg2 b6) b54 (neg2 b52) (neg2 b91) (neg2 b8)

theorem d4226 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 66 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b6 : v 6 := u3x0 (d4222 v h) (neg2 b89) b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  have b47 : v 47 := u3x0 (d4217 v h) (neg2 b89) b63
  have b52 : ¬ v 52 := u6x0 (d4225 v h) (neg2 b6) (neg2 b47) (neg2 b91) (neg2 b45) (neg2 b8)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b68 : ¬ v 68 := u6x0 (d4212 v h) (neg2 b6) (neg2 b47) (neg2 b67) (neg2 b45) b63
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b15 : ¬ v 15 := u5x1 (d2200 v h) (neg2 b8) b63 (neg2 b29) (neg2 b91)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b34 : v 34 := u4x2 h.g5.c1018 b32 b33 b68
  have b20 : ¬ v 20 := u4x1 h.g1.c355 (neg2 b19) (neg2 b47) (neg2 b48)
  have b69 : v 69 := u3x0 h.g8.c1445 b70 b71
  have b18 : v 18 := u4x0 h.g4.c812 b66 b20 (neg2 b65)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b11 : v 11 := u8x1 (d4162 v h) b52 (neg2 b18) b78 b12 b90 (neg2 b89) b63
  exact u3x3 (d1781 v h) (neg2 b11) (neg2 b30) (neg2 b34)

theorem d4227 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b6 : v 6 := u3x0 (d4222 v h) (neg2 b89) b63
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b29 : ¬ v 29 := u4x0 (d4226 v h) b66 (neg2 b89) b63
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  exact u4x4 h.g0.c119 (neg2 b5) (neg2 b11) (neg2 b45) (neg2 b48)

theorem d4228 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b45 : v 45 := u3x0 (d4193 v h) (neg2 b89) b63
  have b33 : ¬ v 33 := u3x0 (d4214 v h) (neg2 b89) b63
  have b90 : ¬ v 90 := u4x0 (d4187 v h) b33 (neg2 b89) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b47 : v 47 := u3x0 (d4217 v h) (neg2 b89) b63
  have b6 : v 6 := u3x0 (d4222 v h) (neg2 b89) b63
  have b52 : ¬ v 52 := u6x0 (d4225 v h) (neg2 b6) (neg2 b47) (neg2 b91) (neg2 b45) (neg2 b8)
  have b66 : v 66 := u3x0 (d4227 v h) (neg2 b89) b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b32 : ¬ v 32 := u7x2 (d2872 v h) b52 b78 (neg2 b35) (neg2 b91) (neg2 b89) b63
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d4229 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 47 ∨ v 6 ∨ ¬ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  exact u7x7 (d4129 v h) b47 b6 b76 b45 (neg2 b66) b59 b87

theorem d4230 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 48 ∨ ¬ v 45 ∨ ¬ v 88 ∨ v 59 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u9x3 (d3733 v h) b61 b48 (neg2 b45) (neg2 b66) (neg2 b49) b59 (neg2 b88) b47
  exact u5x5 (d3108 v h) b47 (neg2 b66) b61 b62 b48

theorem d4232 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 48 ∨ v 47 ∨ v 6 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b45 : v 45 := u5x0 (d4229 v h) b47 b6 (neg2 b66) b63
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g0.c117 (neg2 b5) (neg2 b7) (neg2 b45)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  exact u8x8 (d3193 v h) b47 b46 b44 b24 b6 (neg2 b22) b63 b48

theorem d4233 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 49 ∨ v 47 ∨ v 6 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b45 : v 45 := u5x0 (d4229 v h) b47 b6 (neg2 b66) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b61 : v 61 := u8x0 (d4230 v h) b48 (neg2 b45) (neg2 b88) b59 b47 (neg2 b49) (neg2 b66)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b5 : ¬ v 5 := u6x0 (d4232 v h) b48 b47 b6 (neg2 b90) b63
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b13 : v 13 := u3x2 (d1845 v h) b5 b11
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b44 : ¬ v 44 := u3x0 (d1794 v h) (neg2 b13) (neg2 b49)
  have b46 : ¬ v 46 := u4x2 h.g0.c123 (neg2 b7) (neg2 b13) (neg2 b49)
  have b24 : ¬ v 24 := u4x1 h.g2.c422 (neg2 b22) (neg2 b43) (neg2 b45)
  exact u8x8 (d3193 v h) b47 b46 b44 b24 b6 (neg2 b22) b63 b48

theorem d4234 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 47 ∨ v 6 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b48 : v 48 := u6x0 (d4233 v h) (neg2 b49) b47 b6 (neg2 b90) b63
  have b43 : ¬ v 43 := u4x0 (d3267 v h) (neg2 b49) b6 (neg2 b48)
  have b5 : ¬ v 5 := u7x3 (d3344 v h) (neg2 b49) (neg2 b66) b6 b63 (neg2 b7) (neg2 b48)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  exact u4x4 h.g6.c1177 b44 b47 (neg2 b76) b61

theorem d4235 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 6 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b49 : ¬ v 49 := u5x0 (d4234 v h) b47 b6 (neg2 b90) b63
  have b43 : v 43 := u4x0 h.g6.c1149 b47 b60 b49
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  exact u3x3 (d2318 v h) (neg2 b66) (neg2 b43) (neg2 b44)

theorem d4236 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 45 ∨ v 6 ∨ ¬ v 33 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b47 : v 47 := u4x0 (d4235 v h) b6 (neg2 b90) b63
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b5 : ¬ v 5 := u7x3 (d3354 v h) (neg2 b33) (neg2 b66) b6 b63 (neg2 b7) (neg2 b48)
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b13 : ¬ v 13 := u4x1 h.g0.c18 (neg2 b7) (neg2 b8) (neg2 b14)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  have b50 : ¬ v 50 := u3x1 (d2269 v h) (neg2 b66) (neg2 b51)
  have b27 : ¬ v 27 := u3x0 (d1775 v h) (neg2 b11) (neg2 b23)
  have b24 : ¬ v 24 := u11x6 (d4065 v h) b50 (neg2 b23) b61 (neg2 b77) (neg2 b47) (neg2 b31) (neg2 b88) (neg2 b48) (neg2 b33) b63
  exact u4x4 h.g5.c903 b24 (neg2 b66) b27 b28

theorem d4237 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 6 ∨ ¬ v 33 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u4x0 (d4235 v h) b6 (neg2 b90) b63
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b5 : ¬ v 5 := u7x3 (d3354 v h) (neg2 b33) (neg2 b66) b6 b63 (neg2 b7) (neg2 b48)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b12 : v 12 := u6x0 (d4236 v h) b45 b6 (neg2 b33) (neg2 b90) b63
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b52 : v 52 := u9x0 (d4101 v h) (neg2 b22) (neg2 b23) (neg2 b77) (neg2 b47) b45 (neg2 b12) (neg2 b88) b63
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b13 : v 13 := u3x2 (d1845 v h) b5 b11
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b28 : ¬ v 28 := u3x0 (d1776 v h) (neg2 b13) (neg2 b23)
  have b24 : ¬ v 24 := u4x1 h.g2.c443 (neg2 b22) (neg2 b50) (neg2 b52)
  exact u4x4 h.g5.c903 b24 (neg2 b66) b27 b28

theorem d4238 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 49 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b52 : v 52 := u6x1 (d4012 v h) b50 (neg2 b88) (neg2 b34) (neg2 b33) b63
  have b56 : v 56 := u4x3 h.g6.c1257 b50 b54 b60
  exact u4x4 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b52) (neg2 b56)

theorem d4239 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 45 ∨ v 59 ∨ ¬ v 33 ∨ ¬ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b50 : v 50 := u7x0 (d4238 v h) (neg2 b49) b54 (neg2 b34) (neg2 b45) (neg2 b33) b63
  have b51 : ¬ v 51 := u3x2 (d2269 v h) (neg2 b66) (neg2 b50)
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  have b56 : v 56 := u4x3 h.g7.c1284 b51 b54 b59
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b52 : ¬ v 52 := u4x2 h.g3.c582 (neg2 b45) (neg2 b49) (neg2 b56)
  exact u3x3 h.g7.c1411 (neg2 b88) (neg2 b79) b52

theorem d4240 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 6 ∨ ¬ v 33 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b47 : v 47 := u4x0 (d4235 v h) b6 (neg2 b90) b63
  have b45 : v 45 := u5x0 (d4237 v h) b6 (neg2 b33) (neg2 b90) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b13 : ¬ v 13 := u4x1 h.g0.c18 (neg2 b7) (neg2 b8) (neg2 b14)
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  have b50 : ¬ v 50 := u3x1 (d2269 v h) (neg2 b66) (neg2 b51)
  have b52 : v 52 := u6x1 (d4012 v h) b50 (neg2 b88) (neg2 b34) (neg2 b33) b63
  have b5 : ¬ v 5 := u3x0 (d1796 v h) (neg2 b52) (neg2 b51)
  have b24 : ¬ v 24 := u4x1 h.g2.c448 (neg2 b23) (neg2 b51) (neg2 b52)
  have b11 : v 11 := u3x1 (d1845 v h) b5 b13
  have b27 : v 27 := u4x2 h.g5.c903 b24 (neg2 b66) b28
  exact u3x3 (d1775 v h) (neg2 b27) (neg2 b11) (neg2 b23)

theorem d4241 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 54 ∨ v 59 ∨ ¬ v 7 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b51 : ¬ v 51 := u3x0 (d1797 v h) (neg2 b7) (neg2 b53)
  exact u7x7 (d1478 v h) (neg2 b8) b59 (neg2 b53) b54 b60 (neg2 b7) b51

theorem d4242 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 53 ∨ v 27 ∨ v 54 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b68 : ¬ v 68 := u4x3 h.g4.c893 b24 b63 b27
  exact u4x4 h.g7.c1336 b53 b54 b67 b68

theorem d4243 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 33 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b47 : v 47 := u4x0 (d4235 v h) b6 (neg2 b90) b63
  have b45 : v 45 := u5x0 (d4237 v h) b6 (neg2 b33) (neg2 b90) b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b12 : v 12 := u5x0 (d4240 v h) b6 (neg2 b33) (neg2 b90) b63
  have b27 : ¬ v 27 := u3x0 (d1811 v h) (neg2 b22) (neg2 b12)
  have b11 : ¬ v 11 := u4x1 h.g0.c17 (neg2 b7) (neg2 b8) (neg2 b12)
  have b53 : ¬ v 53 := u5x0 (d4241 v h) b54 b59 (neg2 b7) (neg2 b8)
  have b24 : v 24 := u5x0 (d4242 v h) b53 b27 b54 b63
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b50)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d4244 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 47 ∨ v 67 ∨ v 75 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b46 : v 46 := u4x0 h.g6.c1229 b47 b67 (neg2 b77)
  exact u3x3 (d1827 v h) (neg2 b43) (neg2 b46) (neg2 b8)

theorem d4245 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 6 ∨ ¬ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b76 : v 76 := u5x0 (d4244 v h) b47 b67 b75 (neg2 b8)
  have b45 : v 45 := u3x2 h.g7.c1410 (neg2 b88) (neg2 b76)
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b68 : v 68 := u4x3 h.g6.c1228 b46 b47 b67
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b11 : ¬ v 11 := u5x2 (d1563 v h) (neg2 b66) (neg2 b6) b63 (neg2 b68)
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d4246 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 54 ∨ ¬ v 6 ∨ ¬ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b62 : ¬ v 62 := u4x0 (d1740 v h) b11 (neg2 b8) (neg2 b6)
  have b27 : v 27 := u5x2 (d4170 v h) (neg2 b6) b11 (neg2 b66) (neg2 b8)
  have b50 : v 50 := u4x0 h.g6.c1255 b54 b60 b62
  have b55 : ¬ v 55 := u4x3 h.g2.c446 (neg2 b22) (neg2 b27) (neg2 b50)
  have b52 : ¬ v 52 := u3x0 (d1832 v h) (neg2 b6) (neg2 b50)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d4247 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 6 ∨ ¬ v 33 ∨ ¬ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u4x0 (d4245 v h) (neg2 b6) (neg2 b66) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b11 : v 11 := u5x0 (d4246 v h) b54 (neg2 b6) (neg2 b66) b63
  have b68 : ¬ v 68 := u5x4 (d1563 v h) (neg2 b66) (neg2 b6) (neg2 b11) b63
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b53)
  exact u8x8 (d2062 v h) b52 b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50

theorem d4248 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b6 : v 6 := u4x0 (d4243 v h) (neg2 b33) (neg2 b90) b63
  have b24 : ¬ v 24 := u3x1 (d1808 v h) (neg2 b22) (neg2 b6)
  have b67 : ¬ v 67 := u3x1 h.g7.c1407 (neg2 b88) b24
  have b47 : v 47 := u4x0 (d4245 v h) (neg2 b6) (neg2 b66) b63
  have b45 : v 45 := u5x0 (d4247 v h) (neg2 b6) (neg2 b33) (neg2 b66) b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b11 : v 11 := u5x0 (d4246 v h) b54 (neg2 b6) (neg2 b66) b63
  have b68 : ¬ v 68 := u5x4 (d1563 v h) (neg2 b66) (neg2 b6) (neg2 b11) b63
  have b53 : v 53 := u4x0 h.g7.c1336 b54 b67 b68
  have b50 : ¬ v 50 := u3x2 (d1833 v h) (neg2 b8) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b53)
  exact u6x6 (d4012 v h) b50 b52 (neg2 b88) (neg2 b34) (neg2 b33) b63

theorem d4249 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 6 ∨ v 33 ∨ ¬ v 7 ∨ ¬ v 66 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b32 : ¬ v 32 := u6x0 (d3224 v h) b33 b59 (neg2 b88) (neg2 b5) (neg2 b7)
  have b30 : ¬ v 30 := u3x2 (d1778 v h) (neg2 b31) (neg2 b5)
  have b24 : ¬ v 24 := u3x2 (d1772 v h) (neg2 b23) (neg2 b5)
  have b68 : v 68 := u4x3 h.g5.c1015 b32 b33 (neg2 b70)
  have b61 : v 61 := u4x2 (d2979 v h) b30 b71 b33
  have b27 : v 27 := u4x2 h.g5.c902 b24 (neg2 b66) (neg2 b68)
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  exact u3x3 (d1811 v h) (neg2 b27) (neg2 b22) (neg2 b12)

theorem d4250 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b33 : ¬ v 33 := u3x0 (d4248 v h) (neg2 b90) b63
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b7 : v 7 := u2x1 (d1887 v h) (neg2 b90)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b5 : ¬ v 5 := u6x0 (d4249 v h) b6 b33 (neg2 b7) (neg2 b66) (neg2 b88)
  have b11 : v 11 := u3x2 (d1844 v h) (neg2 b62) b5
  have b12 : ¬ v 12 := u4x3 h.g0.c17 (neg2 b7) (neg2 b11) (neg2 b8)
  have b27 : ¬ v 27 := u3x0 (d1775 v h) (neg2 b11) (neg2 b23)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b28 : ¬ v 28 := u3x0 (d1812 v h) (neg2 b14) (neg2 b22)
  have b30 : v 30 := u4x0 (d2979 v h) b71 b61 b33
  have b24 : v 24 := u4x0 h.g5.c903 (neg2 b66) b27 b28
  exact u4x4 h.g1.c385 (neg2 b23) (neg2 b24) (neg2 b30) (neg2 b31)

theorem d4251 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b66 : v 66 := u2x1 h.g7.c1421 (neg2 b90)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b33 : ¬ v 33 := u3x0 (d4248 v h) (neg2 b90) b63
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b6 : v 6 := u3x0 (d4250 v h) (neg2 b90) b63
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b32 : ¬ v 32 := u4x3 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31)
  have b68 : ¬ v 68 := u5x4 (d1563 v h) (neg2 b66) (neg2 b6) (neg2 b11) b63
  exact u4x4 h.g5.c1015 b32 b33 (neg2 b70) b68

theorem d4252 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 48 ∨ v 11 ∨ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b7 : v 7 := u3x1 (d1853 v h) (neg2 b62) b11
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  exact u9x9 (d3287 v h) b47 (neg2 b8) (neg2 b33) b66 b6 (neg2 b5) b63 (neg2 b7) (neg2 b48)

theorem d4253 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 31 ∨ v 11 ∨ v 45 ∨ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b49 : ¬ v 49 := u3x1 (d1830 v h) (neg2 b43) (neg2 b14)
  have b48 : v 48 := u4x2 h.g6.c1191 b45 b63 b49
  have b62 : ¬ v 62 := u8x0 (d4252 v h) (neg2 b48) b11 b47 (neg2 b33) b66 b6 b63
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b41 : v 41 := u5x1 (d4104 v h) b39 b72 b66 (neg2 b91)
  have b34 : ¬ v 34 := u4x1 h.g2.c481 (neg2 b33) (neg2 b40) (neg2 b41)
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  exact u5x5 (d4210 v h) (neg2 b14) (neg2 b35) b71 (neg2 b91) (neg2 b8)

theorem d4254 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 11 ∨ v 45 ∨ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b12 : v 12 := u9x0 (d4253 v h) b31 b11 b45 b47 (neg2 b33) b66 b6 b63
  have b48 : ¬ v 48 := u3x0 (d1829 v h) (neg2 b43) (neg2 b12)
  have b20 : ¬ v 20 := u4x3 h.g0.c164 (neg2 b8) (neg2 b12) (neg2 b18)
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b19 : v 19 := u4x1 h.g4.c776 b15 b20 (neg2 b65)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b5 : v 5 := u3x0 (d1845 v h) b11 b13
  have b7 : v 7 := u3x0 (d1854 v h) b11 b13
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b73 : ¬ v 73 := u5x0 (d2227 v h) (neg2 b88) (neg2 b5) (neg2 b7) (neg2 b91)
  have b42 : v 42 := u8x0 (d3999 v h) (neg2 b19) (neg2 b75) (neg2 b18) (neg2 b34) (neg2 b33) b66 b59
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b40 : v 40 := u4x1 h.g5.c1040 b36 b60 (neg2 b74)
  have b41 : v 41 := u6x0 (d2660 v h) (neg2 b74) b63 (neg2 b7) (neg2 b5) b66
  exact u4x4 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d4255 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 45 ∨ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b31 : v 31 := u8x0 (d4254 v h) b11 b45 b47 (neg2 b33) b66 b6 b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b48 : v 48 := u7x6 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) (neg2 b31) b63
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b62 : ¬ v 62 := u8x0 (d4252 v h) (neg2 b48) b11 b47 (neg2 b33) b66 b6 b63
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b32 : ¬ v 32 := u6x1 (d3136 v h) (neg2 b18) (neg2 b64) b62 (neg2 b33) (neg2 b8)
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b34 : v 34 := u5x1 (d4159 v h) b32 b66 b69 (neg2 b91)
  have b41 : v 41 := u5x1 (d4104 v h) b39 b72 b66 (neg2 b91)
  exact u4x4 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d4257 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 78 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b52 : ¬ v 52 := u4x2 h.g2.c454 (neg2 b24) (neg2 b26) (neg2 b54)
  exact u5x5 (d1990 v h) b52 (neg2 b88) b55 b63 b78

theorem d4258 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b11 : v 11 := u7x0 (d4255 v h) b45 b47 (neg2 b33) b66 b6 b63
  have b48 : ¬ v 48 := u3x2 (d1793 v h) (neg2 b44) (neg2 b11)
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b75 : v 75 := u5x2 (d2163 v h) b46 (neg2 b91) b48 b66
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b31 : ¬ v 31 := u7x4 (d2884 v h) b46 b66 (neg2 b33) (neg2 b91) b63 b48
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b34 : v 34 := u5x1 (d3350 v h) b31 (neg2 b88) b69 b63
  have b42 : v 42 := u8x0 (d3999 v h) (neg2 b19) (neg2 b75) (neg2 b18) (neg2 b34) (neg2 b33) b66 b59
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b54 : ¬ v 54 := u6x0 (d4257 v h) (neg2 b34) (neg2 b26) b78 (neg2 b33) b63
  have b56 : v 56 := u5x0 (d2549 v h) b54 b59 b60 (neg2 b75)
  have b50 : ¬ v 50 := u4x2 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b56)
  have b52 : v 52 := u6x1 (d4012 v h) b50 (neg2 b88) (neg2 b34) (neg2 b33) b63
  have b38 : ¬ v 38 := u4x0 h.g3.c561 (neg2 b42) (neg2 b52) (neg2 b56)
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b41 : v 41 := u5x1 (d4126 v h) b38 (neg2 b88) b72 b63
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b40 : ¬ v 40 := u4x2 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u4x4 h.g5.c1040 b36 b40 b60 (neg2 b74)

theorem d4259 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 11 ∨ v 75 ∨ v 47 ∨ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b7 : v 7 := u3x1 (d1853 v h) (neg2 b62) b11
  have b5 : v 5 := u3x1 (d1844 v h) (neg2 b62) b11
  exact u7x7 (d2916 v h) b75 (neg2 b88) (neg2 b91) b63 (neg2 b7) (neg2 b5) b48

theorem d4260 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 34 ∨ ¬ v 14 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  exact u5x5 (d4210 v h) (neg2 b14) (neg2 b35) b71 (neg2 b91) (neg2 b8)

theorem d4261 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u6x0 (d4258 v h) b47 (neg2 b33) b66 b6 b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b48 : v 48 := u6x0 (d4259 v h) b11 b75 b47 b66 b63
  have b62 : ¬ v 62 := u8x0 (d4252 v h) (neg2 b48) b11 b47 (neg2 b33) b66 b6 b63
  have b43 : v 43 := u4x0 h.g6.c1147 b47 b60 b62
  have b39 : ¬ v 39 := u4x0 (d3849 v h) (neg2 b18) b62 (neg2 b8)
  have b22 : ¬ v 22 := u4x0 h.g2.c422 (neg2 b24) (neg2 b43) (neg2 b45)
  have b49 : ¬ v 49 := u7x3 (d4200 v h) (neg2 b43) b6 b66 (neg2 b91) b75 (neg2 b8)
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b26 : v 26 := u4x1 h.g4.c853 b22 (neg2 b67) b62
  have b44 : v 44 := u4x0 h.g6.c1176 b47 b59 b49
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b40 : v 40 := u6x0 (d3813 v h) b59 (neg2 b43) b62 (neg2 b44) b61
  have b41 : v 41 := u5x1 (d4104 v h) b39 b72 b66 (neg2 b91)
  have b34 : ¬ v 34 := u4x1 h.g2.c481 (neg2 b33) (neg2 b40) (neg2 b41)
  have b31 : v 31 := u4x0 (d4260 v h) b34 (neg2 b14) b63
  exact u4x4 h.g1.c391 (neg2 b24) (neg2 b26) (neg2 b31) (neg2 b33)

theorem d4262 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u6x0 (d4258 v h) b47 (neg2 b33) b66 b6 b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b49 : v 49 := u4x1 (d3858 v h) b47 b48 (neg2 b8)
  have b14 : ¬ v 14 := u4x1 h.g1.c249 (neg2 b8) (neg2 b46) (neg2 b49)
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b21 : ¬ v 21 := u4x1 h.g1.c354 (neg2 b18) (neg2 b46) (neg2 b49)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b19 : v 19 := u4x1 h.g4.c771 b15 b60 b21
  have b29 : ¬ v 29 := u6x2 (d3978 v h) (neg2 b12) (neg2 b49) (neg2 b33) (neg2 b91) b63
  have b32 : ¬ v 32 := u4x2 h.g1.c310 (neg2 b18) (neg2 b19) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b34 : v 34 := u5x1 (d4159 v h) b32 b66 b69 (neg2 b91)
  have b50 : v 50 := u9x4 (d3979 v h) b48 (neg2 b88) (neg2 b34) b75 (neg2 b33) b66 (neg2 b91) b63
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b56 : v 56 := u6x0 (d3991 v h) b55 (neg2 b45) (neg2 b46) b66 b63
  have b80 : ¬ v 80 := u4x3 h.g7.c1325 b53 b66 b55
  have b68 : v 68 := u4x3 h.g7.c1324 b53 b66 b55
  have b78 : v 78 := u3x0 h.g8.c1448 b79 b80
  have b26 : v 26 := u8x2 (d4047 v h) (neg2 b68) b55 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63
  have b51 : v 51 := u2x1 (d1884 v h) (neg2 b78)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b42 : v 42 := u9x0 (d3995 v h) (neg2 b51) (neg2 b26) (neg2 b50) (neg2 b24) (neg2 b34) (neg2 b33) b59 b63
  have b38 : ¬ v 38 := u4x0 h.g3.c540 (neg2 b42) (neg2 b45) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 h.g3.c552 (neg2 b42) (neg2 b50) (neg2 b56)
  have b41 : v 41 := u5x1 (d4126 v h) b38 (neg2 b88) b72 b63
  have b40 : v 40 := u6x0 (d4142 v h) b36 (neg2 b49) (neg2 b76) (neg2 b88) b72
  exact u4x4 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40) (neg2 b41)

theorem d4263 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b45 : v 45 := u6x0 (d4258 v h) b47 (neg2 b33) b66 b6 b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b11 : v 11 := u6x0 (d4261 v h) b47 (neg2 b33) b66 b6 b63
  have b48 : v 48 := u6x0 (d4262 v h) b47 (neg2 b33) b66 b6 b63
  have b44 : ¬ v 44 := u3x0 (d1793 v h) (neg2 b11) (neg2 b48)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b77 : ¬ v 77 := u4x3 h.g6.c1175 b44 b47 b59
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : ¬ v 46 := u4x2 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b48)
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d4264 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 45 ∨ ¬ v 47 ∨ ¬ v 33 ∨ v 66 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b35 : ¬ v 35 := u4x1 h.g2.c503 (neg2 b33) (neg2 b47) (neg2 b49)
  have b46 : ¬ v 46 := u6x3 (d3541 v h) (neg2 b18) (neg2 b8) (neg2 b47) (neg2 b49) (neg2 b64)
  have b43 : v 43 := u2x1 (d1877 v h) (neg2 b75)
  have b44 : v 44 := u2x1 (d1883 v h) (neg2 b75)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b32 : ¬ v 32 := u7x3 (d4056 v h) (neg2 b64) (neg2 b44) (neg2 b43) (neg2 b65) (neg2 b33) (neg2 b91)
  have b34 : v 34 := u4x2 h.g5.c1002 b32 b66 b35
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b42 : v 42 := u8x0 (d3999 v h) (neg2 b19) (neg2 b75) (neg2 b18) (neg2 b34) (neg2 b33) b66 b59
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b36 : ¬ v 36 := u4x0 h.g3.c531 (neg2 b42) (neg2 b43) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 h.g3.c545 (neg2 b42) (neg2 b47) (neg2 b49)
  have b54 : ¬ v 54 := u6x0 (d4257 v h) (neg2 b34) (neg2 b26) b78 (neg2 b33) b63
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  have b56 : v 56 := u5x0 (d2549 v h) b54 b59 b60 (neg2 b75)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b50 : ¬ v 50 := u4x2 h.g3.c573 (neg2 b43) (neg2 b49) (neg2 b56)
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b52 : v 52 := u6x1 (d4012 v h) b50 (neg2 b88) (neg2 b34) (neg2 b33) b63
  exact u4x4 h.g3.c561 (neg2 b38) (neg2 b42) (neg2 b52) (neg2 b56)

theorem d4265 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 34 ∨ ¬ v 33 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b14 : ¬ v 14 := u4x2 (d4260 v h) b31 b34 b63
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b71 : ¬ v 71 := u4x3 h.g5.c974 b31 b63 b34
  exact u7x7 (d4211 v h) b6 b14 b71 (neg2 b91) (neg2 b33) (neg2 b65) (neg2 b8)

theorem d4267 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u5x0 (d4263 v h) (neg2 b33) b66 b6 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u5x0 (d4265 v h) b34 (neg2 b33) b6 b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b26 : ¬ v 26 := u4x1 h.g1.c391 (neg2 b24) (neg2 b31) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  have b32 : v 32 := u5x0 (d4159 v h) b34 b66 b69 (neg2 b91)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b19 : ¬ v 19 := u4x1 h.g1.c310 (neg2 b18) (neg2 b32) (neg2 b33)
  have b50 : v 50 := u8x0 (d4037 v h) b79 (neg2 b47) (neg2 b88) (neg2 b48) (neg2 b31) (neg2 b33) b63
  have b65 : ¬ v 65 := u4x3 h.g4.c770 b15 b19 b60
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b68 : v 68 := u4x3 h.g7.c1324 b53 b66 b55
  exact u8x8 (d4047 v h) (neg2 b68) b55 b26 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63

theorem d4268 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b47 : v 47 := u5x0 (d4263 v h) (neg2 b33) b66 b6 b63
  have b48 : ¬ v 48 := u5x0 (d4267 v h) (neg2 b33) b66 b6 b63
  have b45 : v 45 := u7x1 (d4264 v h) b48 (neg2 b47) (neg2 b33) b66 b59 b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b34 : v 34 := u5x1 (d4265 v h) b31 (neg2 b33) b6 b63
  have b65 : ¬ v 65 := u6x1 (d2836 v h) (neg2 b18) b60 (neg2 b47) (neg2 b46) (neg2 b8)
  have b50 : v 50 := u9x4 (d3979 v h) b48 (neg2 b88) (neg2 b34) b75 (neg2 b33) b66 (neg2 b91) b63
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b68 : v 68 := u4x3 h.g7.c1324 b53 b66 b55
  exact u8x8 (d4047 v h) (neg2 b68) b55 b26 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63

theorem d4269 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 12 ∨ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b32 : ¬ v 32 := u4x2 h.g0.c206 (neg2 b8) (neg2 b12) (neg2 b34)
  have b29 : ¬ v 29 := u3x2 (d1817 v h) (neg2 b34) (neg2 b12)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  exact u4x4 (d1680 v h) b29 b33 b70 b60

theorem d4270 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 45 ∨ v 47 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b72 : ¬ v 72 := u3x0 (d3032 v h) (neg2 b44) (neg2 b43)
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b49 : v 49 := u4x1 (d3858 v h) b47 b48 (neg2 b8)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b14 : ¬ v 14 := u3x2 (d1830 v h) (neg2 b43) (neg2 b49)
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u4x0 (d4269 v h) (neg2 b12) b33 b63
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b32 : v 32 := u5x0 (d4159 v h) b34 b66 b69 (neg2 b91)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b55 : v 55 := u8x1 (d2244 v h) b78 b63 b66 b79 (neg2 b32) (neg2 b31) (neg2 b88)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b53 : ¬ v 53 := u4x2 h.g1.c269 (neg2 b8) (neg2 b12) (neg2 b55)
  have b54 : v 54 := u7x2 (d2250 v h) (neg2 b91) (neg2 b70) b53 (neg2 b43) (neg2 b44) (neg2 b88)
  have b41 : v 41 := u8x0 (d4105 v h) b72 (neg2 b35) (neg2 b31) (neg2 b32) b66 (neg2 b91) b63
  have b40 : ¬ v 40 := u9x0 (d4103 v h) (neg2 b54) (neg2 b26) (neg2 b75) (neg2 b65) (neg2 b88) b66 (neg2 b91) b63
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  exact u6x6 (d4149 v h) b40 b36 (neg2 b32) (neg2 b35) b72 (neg2 b91)

theorem d4271 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 47 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b48 : v 48 := u6x0 (d4270 v h) b45 b47 b66 b6 b63
  have b12 : ¬ v 12 := u3x2 (d1829 v h) (neg2 b48) (neg2 b43)
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b29 : ¬ v 29 := u6x4 (d2190 v h) b61 b47 (neg2 b43) b33 b59
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  exact u5x5 (d4210 v h) (neg2 b14) (neg2 b35) b71 (neg2 b91) (neg2 b8)

theorem d4272 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 47 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u5x0 (d4271 v h) b47 b66 b6 b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b49 : v 49 := u4x1 (d3858 v h) b47 b48 (neg2 b8)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b14 : ¬ v 14 := u4x1 h.g1.c249 (neg2 b8) (neg2 b46) (neg2 b49)
  have b70 : ¬ v 70 := u5x0 (d4108 v h) (neg2 b45) (neg2 b46) (neg2 b88) (neg2 b91)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  exact u5x5 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60

theorem d4273 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 48 ∨ ¬ v 45 ∨ v 47 ∨ v 33 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b44 : v 44 := u4x0 h.g6.c1174 b47 b59 b61
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b31 : ¬ v 31 := u4x1 h.g2.c490 (neg2 b30) (neg2 b44) (neg2 b45)
  have b34 : ¬ v 34 := u4x1 h.g2.c493 (neg2 b30) (neg2 b44) (neg2 b48)
  exact u4x4 (d4260 v h) b31 b34 (neg2 b14) b63

theorem d4274 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b45 : v 45 := u5x0 (d4271 v h) b47 b66 b6 b63
  have b48 : v 48 := u5x0 (d4272 v h) b47 b66 b6 b63
  have b12 : v 12 := u7x0 (d4273 v h) (neg2 b48) (neg2 b45) b47 b33 b6 b63
  have b46 : ¬ v 46 := u4x2 h.g1.c248 (neg2 b8) (neg2 b12) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  exact u4x4 (d2033 v h) b43 b60 b76 b47

theorem d4275 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 45 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b49 : v 49 := u4x3 h.g6.c1191 b45 b63 b48
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b77 : ¬ v 77 := u4x3 h.g6.c1190 b45 b63 b48
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b69 : ¬ v 69 := u2x0 (d2864 v h) (neg2 b75)
  have b14 : ¬ v 14 := u5x0 (d4188 v h) (neg2 b49) (neg2 b91) b77 (neg2 b8)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b34 : ¬ v 34 := u4x0 (d4269 v h) (neg2 b12) b33 b63
  have b31 : v 31 := u5x0 (d3350 v h) b34 (neg2 b88) b69 b63
  have b32 : v 32 := u5x0 (d4159 v h) b34 b66 b69 (neg2 b91)
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b55 : v 55 := u8x1 (d2244 v h) b78 b63 b66 b79 (neg2 b32) (neg2 b31) (neg2 b88)
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b41 : v 41 := u8x0 (d4105 v h) b72 (neg2 b35) (neg2 b31) (neg2 b32) b66 (neg2 b91) b63
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b40 : ¬ v 40 := u5x1 (d4143 v h) (neg2 b55) (neg2 b41) b79 (neg2 b12)
  exact u6x6 (d4149 v h) b40 b36 (neg2 b32) (neg2 b35) b72 (neg2 b91)

theorem d4276 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 77 ∨ v 11 ∨ v 61 ∨ ¬ v 14 ∨ v 45 ∨ ¬ v 47 ∨ v 33 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b68 : ¬ v 68 := u12x3 (d4110 v h) b31 b61 (neg2 b14) (neg2 b77) (neg2 b47) b45 (neg2 b24) (neg2 b88) b33 b59 b63
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b7 : v 7 := u3x2 (d1852 v h) b68 b11
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c18 (neg2 b7) (neg2 b8) (neg2 b14)
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b5 : v 5 := u3x0 (d1845 v h) b11 b13
  exact u5x5 (d4091 v h) (neg2 b5) (neg2 b52) b61 (neg2 b24) b59

theorem d4277 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 61 ∨ ¬ v 14 ∨ ¬ v 48 ∨ v 45 ∨ ¬ v 47 ∨ v 33 ∨ v 59 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b44 : ¬ v 44 := u4x2 h.g2.c493 (neg2 b30) (neg2 b34) (neg2 b48)
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b75 : ¬ v 75 := u2x0 (d1883 v h) b44
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b31 : v 31 := u10x0 (d4276 v h) (neg2 b77) b11 b61 (neg2 b14) b45 (neg2 b47) b33 b59 b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b5 : ¬ v 5 := u5x3 (d2638 v h) (neg2 b31) (neg2 b24) b59 b61
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  exact u3x3 (d1844 v h) (neg2 b62) b5 b11

theorem d4278 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 45 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b48 : v 48 := u5x0 (d4275 v h) b45 b66 b6 b63
  have b47 : v 47 := u4x0 (d4274 v h) b66 b6 b63
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b34 : ¬ v 34 := u9x0 (d4277 v h) b61 (neg2 b14) (neg2 b48) b45 (neg2 b47) b33 b59 b63
  have b31 : v 31 := u4x0 (d4260 v h) b34 (neg2 b14) b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  exact u5x5 (d4210 v h) (neg2 b14) (neg2 b35) b71 (neg2 b91) (neg2 b8)

theorem d4279 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 12 ∨ v 33 ∨ v 59 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b30 : v 30 := u4x0 (d2290 v h) b33 b70 b59
  exact u5x5 (d2215 v h) (neg2 b12) (neg2 b29) (neg2 b30) (neg2 b91) b60

theorem d4280 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b47 : v 47 := u4x0 (d4274 v h) b66 b6 b63
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b48 : v 48 := u5x0 (d4275 v h) b45 b66 b6 b63
  have b12 : v 12 := u5x0 (d4278 v h) b45 b66 b6 b63
  have b70 : v 70 := u5x0 (d4279 v h) (neg2 b12) b33 b59 (neg2 b91)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b50 : v 50 := u9x0 (d4117 v h) b79 (neg2 b32) (neg2 b70) (neg2 b47) (neg2 b48) (neg2 b88) b66 b63
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b78 : v 78 := u8x0 (d2244 v h) b55 b63 b66 b79 (neg2 b32) (neg2 b31) (neg2 b88)
  have b72 : ¬ v 72 := u2x1 (d1616 v h) (neg2 b78)
  have b41 : v 41 := u8x0 (d4105 v h) b72 (neg2 b35) (neg2 b31) (neg2 b32) b66 (neg2 b91) b63
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  exact u6x6 (d4149 v h) b40 b36 (neg2 b32) (neg2 b35) b72 (neg2 b91)

theorem d4281 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u4x0 (d4280 v h) b66 b6 b63
  have b47 : v 47 := u4x0 (d4274 v h) b66 b6 b63
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b65 : ¬ v 65 := u6x1 (d2836 v h) (neg2 b18) b60 (neg2 b47) (neg2 b46) (neg2 b8)
  have b70 : ¬ v 70 := u5x0 (d4108 v h) (neg2 b45) (neg2 b46) (neg2 b88) (neg2 b91)
  have b12 : v 12 := u3x0 (d1861 v h) b65 b6
  exact u5x5 (d4279 v h) b70 (neg2 b12) b33 b59 (neg2 b91)

theorem d4282 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b47 : v 47 := u4x0 (d4274 v h) b66 b6 b63
  have b45 : v 45 := u4x0 (d4280 v h) b66 b6 b63
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b14 : v 14 := u4x3 h.g4.c705 b6 b63 b12
  have b61 : ¬ v 61 := u3x0 (d1862 v h) b12 b6
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b23 : v 23 := u4x0 h.g4.c880 b26 (neg2 b67) b61
  have b5 : ¬ v 5 := u3x1 (d1772 v h) (neg2 b23) (neg2 b24)
  have b31 : ¬ v 31 := u4x3 h.g1.c385 (neg2 b23) (neg2 b24) (neg2 b30)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b34 : v 34 := u4x1 (d4260 v h) b31 (neg2 b14) b63
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b11 : ¬ v 11 := u3x0 (d1781 v h) (neg2 b30) (neg2 b34)
  have b22 : ¬ v 22 := u4x0 h.g1.c379 (neg2 b23) (neg2 b29) (neg2 b30)
  have b62 : ¬ v 62 := u3x0 (d1844 v h) b5 b11
  exact u4x4 h.g4.c853 b22 b26 (neg2 b67) b62

theorem d4283 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b33 : ¬ v 33 := u4x0 (d4268 v h) b66 b6 b63
  have b47 : v 47 := u4x0 (d4274 v h) b66 b6 b63
  have b45 : v 45 := u4x0 (d4280 v h) b66 b6 b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b46 : ¬ v 46 := u4x0 (d4281 v h) b66 b6 b63
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b12 : v 12 := u4x0 (d4282 v h) b66 b6 b63
  have b70 : v 70 := u5x0 (d4279 v h) (neg2 b12) b33 b59 (neg2 b91)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b50 : v 50 := u9x0 (d4117 v h) b79 (neg2 b32) (neg2 b70) (neg2 b47) (neg2 b48) (neg2 b88) b66 b63
  have b53 : ¬ v 53 := u3x1 (d1833 v h) (neg2 b8) (neg2 b50)
  have b55 : ¬ v 55 := u3x0 (d1835 v h) (neg2 b12) (neg2 b50)
  have b68 : v 68 := u4x3 h.g7.c1324 b53 b66 b55
  exact u8x8 (d4047 v h) (neg2 b68) b55 b26 (neg2 b50) (neg2 b24) (neg2 b88) b59 b63

theorem d4284 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 45 ∨ ¬ v 33 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b47 : v 47 := u5x1 (d4229 v h) b45 b6 (neg2 b66) b63
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u5x0 (d4265 v h) b34 (neg2 b33) b6 b63
  have b54 : ¬ v 54 := u7x1 (d3404 v h) (neg2 b33) (neg2 b47) (neg2 b88) (neg2 b66) b63 (neg2 b48)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b50 : v 50 := u11x0 (d4065 v h) (neg2 b23) b61 (neg2 b77) (neg2 b47) (neg2 b31) (neg2 b24) (neg2 b88) (neg2 b48) (neg2 b33) b63
  have b51 : v 51 := u4x0 h.g6.c1282 b54 b59 b61
  exact u3x3 (d2269 v h) (neg2 b66) (neg2 b50) (neg2 b51)

theorem d4286 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 40 ∨ ¬ v 53 ∨ ¬ v 52 ∨ v 72 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b38 : v 38 := u5x0 (d4126 v h) b41 (neg2 b88) b72 b63
  have b39 : v 39 := u5x0 (d4123 v h) b40 b41 b72 (neg2 b91)
  exact u4x4 h.g3.c558 (neg2 b38) (neg2 b39) (neg2 b52) (neg2 b53)

theorem d4288 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 31 ∨ ¬ v 48 ∨ ¬ v 47 ∨ ¬ v 33 ∨ v 72 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b40)
  exact u5x5 (d4126 v h) b38 b41 (neg2 b88) b72 b63

theorem d4289 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 33 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b47 : v 47 := u5x1 (d4229 v h) b45 b6 (neg2 b66) b63
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u5x0 (d4265 v h) b34 (neg2 b33) b6 b63
  have b61 : v 61 := u5x0 (d4284 v h) b45 (neg2 b33) b6 b63
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b52 : v 52 := u9x0 (d4101 v h) (neg2 b22) (neg2 b23) (neg2 b77) (neg2 b47) b45 (neg2 b12) (neg2 b88) b63
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  have b79 : v 79 := u8x1 (d4037 v h) b50 (neg2 b47) (neg2 b88) (neg2 b48) (neg2 b31) (neg2 b33) b63
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b40 : ¬ v 40 := u7x0 (d4288 v h) (neg2 b31) (neg2 b48) (neg2 b47) (neg2 b33) b72 b63
  have b41 : v 41 := u6x0 (d4286 v h) b40 (neg2 b53) (neg2 b52) b72 b63
  have b39 : ¬ v 39 := u4x2 h.g1.c227 (neg2 b8) (neg2 b12) (neg2 b41)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4290 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 72 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b38 : ¬ v 38 := u4x0 h.g3.c559 (neg2 b40) (neg2 b52) (neg2 b54)
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  exact u5x5 (d4126 v h) b38 b41 (neg2 b88) b72 b63

theorem d4291 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 76 ∨ v 72 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b36 : v 36 := u6x1 (d4142 v h) b40 (neg2 b49) (neg2 b76) (neg2 b88) b72
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b41 : ¬ v 41 := u3x0 (d1823 v h) (neg2 b12) (neg2 b36)
  exact u5x5 (d4123 v h) b39 b40 b41 b72 (neg2 b91)

theorem d4292 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 47 ∨ ¬ v 33 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b45 : v 45 := u4x0 (d4289 v h) (neg2 b33) b6 b63
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b44 : ¬ v 44 := u4x2 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b45)
  have b12 : v 12 := u7x3 (d2778 v h) b47 b44 b43 (neg2 b88) b60 (neg2 b91)
  have b40 : v 40 := u6x0 (d4291 v h) (neg2 b12) (neg2 b49) (neg2 b76) b72 b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b54 : v 54 := u8x1 (d4239 v h) (neg2 b49) (neg2 b34) (neg2 b45) b59 (neg2 b33) (neg2 b66) b63
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b52 : ¬ v 52 := u7x1 (d4290 v h) (neg2 b40) (neg2 b54) (neg2 b34) (neg2 b33) b72 b63
  exact u4x4 h.g7.c1298 b52 b63 b55 (neg2 b80)

theorem d4293 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b45 : v 45 := u4x0 (d4289 v h) (neg2 b33) b6 b63
  have b44 : ¬ v 44 := u4x2 h.g2.c427 (neg2 b23) (neg2 b24) (neg2 b45)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b12 : v 12 := u7x3 (d2778 v h) b47 b44 b43 (neg2 b88) b60 (neg2 b91)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b40 : v 40 := u6x0 (d4291 v h) (neg2 b12) (neg2 b49) (neg2 b76) b72 b63
  have b34 : ¬ v 34 := u5x0 (d4292 v h) b47 (neg2 b33) b6 b63
  have b31 : v 31 := u5x0 (d4265 v h) b34 (neg2 b33) b6 b63
  have b38 : ¬ v 38 := u4x2 h.g2.c475 (neg2 b31) (neg2 b33) (neg2 b40)
  have b41 : v 41 := u5x1 (d4126 v h) b38 (neg2 b88) b72 b63
  have b55 : ¬ v 55 := u5x0 (d4143 v h) (neg2 b40) (neg2 b41) b79 (neg2 b12)
  have b52 : v 52 := u4x0 h.g7.c1298 b63 b55 (neg2 b80)
  have b54 : ¬ v 54 := u4x3 h.g2.c517 (neg2 b31) (neg2 b33) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d4294 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 66 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b50 : ¬ v 50 := u3x1 (d2269 v h) (neg2 b66) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b51)
  exact u6x6 (d4012 v h) b50 b52 (neg2 b88) (neg2 b34) (neg2 b33) b63

theorem d4295 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 45 ∨ ¬ v 33 ∨ v 72 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b38 : ¬ v 38 := u4x0 h.g3.c538 (neg2 b40) (neg2 b45) (neg2 b47)
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  exact u5x5 (d4126 v h) b38 b41 (neg2 b88) b72 b63

theorem d4296 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b45 : v 45 := u4x0 (d4289 v h) (neg2 b33) b6 b63
  have b47 : v 47 := u4x0 (d4293 v h) (neg2 b33) b6 b63
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b34 : v 34 := u5x1 (d4265 v h) b31 (neg2 b33) b6 b63
  have b54 : ¬ v 54 := u8x0 (d3197 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b88) b78 (neg2 b33) b63
  have b51 : ¬ v 51 := u5x0 (d4294 v h) (neg2 b34) (neg2 b33) (neg2 b66) b63
  have b61 : v 61 := u4x3 h.g6.c1282 b51 b54 b59
  have b80 : ¬ v 80 := u4x3 h.g6.c1283 b51 b54 b59
  have b12 : v 12 := u3x1 (d1862 v h) (neg2 b61) b6
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  have b40 : ¬ v 40 := u7x0 (d4295 v h) (neg2 b34) (neg2 b47) (neg2 b45) (neg2 b33) b72 b63
  have b41 : v 41 := u6x0 (d4286 v h) b40 (neg2 b53) (neg2 b52) b72 b63
  have b39 : ¬ v 39 := u4x2 h.g1.c227 (neg2 b8) (neg2 b12) (neg2 b41)
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4297 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b33 : ¬ v 33 := u3x0 (d4296 v h) b6 b63
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b14 : ¬ v 14 := u5x0 (d4210 v h) (neg2 b35) b71 (neg2 b91) (neg2 b8)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b75 : ¬ v 75 := u2x0 (d3469 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b23 : v 23 := u2x1 (d1880 v h) (neg2 b66)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b47 : v 47 := u5x1 (d4229 v h) b45 b6 (neg2 b66) b63
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b52 : v 52 := u9x0 (d4101 v h) (neg2 b22) (neg2 b23) (neg2 b77) (neg2 b47) b45 (neg2 b12) (neg2 b88) b63
  have b51 : ¬ v 51 := u4x2 h.g2.c448 (neg2 b23) (neg2 b24) (neg2 b52)
  have b54 : v 54 := u4x1 h.g6.c1283 b51 b59 (neg2 b80)
  have b38 : ¬ v 38 := u7x0 (d4130 v h) (neg2 b54) (neg2 b52) (neg2 b31) (neg2 b35) (neg2 b24) (neg2 b22)
  have b73 : ¬ v 73 := u3x1 h.g7.c1409 (neg2 b88) b38
  have b41 : v 41 := u5x1 (d4126 v h) b38 (neg2 b88) b72 b63
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b36 : ¬ v 36 := u3x2 (d1823 v h) (neg2 b41) (neg2 b12)
  have b40 : ¬ v 40 := u4x0 h.g3.c544 (neg2 b41) (neg2 b47) (neg2 b48)
  exact u4x4 h.g5.c1040 b36 b40 b60 (neg2 b74)

theorem d4298 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 47 ∨ ¬ v 45 ∨ v 79 ∨ ¬ v 22 ∨ ¬ v 24 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b54 : ¬ v 54 := u4x3 h.g3.c580 (neg2 b45) (neg2 b47) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g2.c443 (neg2 b22) (neg2 b24) (neg2 b52)
  exact u4x4 (d1672 v h) b50 b54 b79 b60

theorem d4299 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b78 : ¬ v 78 := u2x0 (d2998 v h) (neg2 b66)
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : v 22 := u2x1 (d1874 v h) (neg2 b66)
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b33 : ¬ v 33 := u3x0 (d4296 v h) b6 b63
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b45 : v 45 := u3x0 (d4297 v h) b6 b63
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b43 : ¬ v 43 := u4x2 h.g2.c422 (neg2 b22) (neg2 b24) (neg2 b45)
  have b47 : v 47 := u5x1 (d4132 v h) b43 (neg2 b32) (neg2 b35) (neg2 b91)
  have b52 : ¬ v 52 := u6x0 (d4298 v h) (neg2 b47) (neg2 b45) b79 (neg2 b22) (neg2 b24)
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b14 : ¬ v 14 := u5x0 (d4210 v h) (neg2 b35) b71 (neg2 b91) (neg2 b8)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b38 : ¬ v 38 := u4x0 h.g3.c538 (neg2 b40) (neg2 b45) (neg2 b47)
  have b41 : ¬ v 41 := u5x2 (d4143 v h) (neg2 b55) (neg2 b40) b79 (neg2 b12)
  exact u5x5 (d4126 v h) b38 b41 (neg2 b88) b72 b63

theorem d4300 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b66 : v 66 := u3x0 (d4283 v h) b6 b63
  have b29 : ¬ v 29 := u2x1 (d2026 v h) (neg2 b66)
  have b72 : ¬ v 72 := u2x0 (d2971 v h) (neg2 b66)
  have b33 : ¬ v 33 := u3x0 (d4296 v h) b6 b63
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b14 : ¬ v 14 := u5x0 (d4210 v h) (neg2 b35) b71 (neg2 b91) (neg2 b8)
  have b12 : v 12 := u3x1 (d1863 v h) b14 b6
  have b40 : ¬ v 40 := u3x0 (d4299 v h) b6 b63
  have b36 : v 36 := u6x1 (d4149 v h) b40 (neg2 b32) (neg2 b35) b72 (neg2 b91)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b41 : ¬ v 41 := u3x0 (d1823 v h) (neg2 b12) (neg2 b36)
  exact u5x5 (d4123 v h) b39 b40 b41 b72 (neg2 b91)

theorem d4301 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 41 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b39 : v 39 := u5x0 (d4104 v h) b41 b72 b66 (neg2 b91)
  have b38 : v 38 := u5x0 (d4126 v h) b41 (neg2 b88) b72 b63
  exact u4x4 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b38) (neg2 b39)

theorem d4302 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  have b72 : v 72 := u3x0 (d4301 v h) b41 b63
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b75 : ¬ v 75 := u2x1 (d2504 v h) (neg2 b72)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b68 : v 68 := u4x3 h.g6.c1108 b39 b66 b41
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b54 : ¬ v 54 := u6x0 (d4257 v h) (neg2 b34) (neg2 b26) b78 (neg2 b33) b63
  have b52 : ¬ v 52 := u5x2 (d4190 v h) (neg2 b6) b54 (neg2 b91) (neg2 b8)
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  have b50 : v 50 := u6x0 (d4012 v h) b52 (neg2 b88) (neg2 b34) (neg2 b33) b63
  exact u4x4 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50) (neg2 b55)

theorem d4303 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  exact u4x4 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52) (neg2 b53)

theorem d4304 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b42 : ¬ v 42 := u4x3 h.g2.c482 (neg2 b33) (neg2 b35) (neg2 b40)
  have b39 : ¬ v 39 := u4x2 h.g1.c331 (neg2 b18) (neg2 b19) (neg2 b40)
  exact u8x8 (d2183 v h) b79 b42 (neg2 b40) b39 b60 (neg2 b19) (neg2 b18) (neg2 b29)

theorem d4305 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 43 ∨ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b34 : ¬ v 34 := u6x0 (d4302 v h) (neg2 b40) (neg2 b43) b45 (neg2 b33) b63
  have b31 : v 31 := u5x0 (d4304 v h) b34 (neg2 b40) (neg2 b33) b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u5x5 (d4159 v h) b32 b34 b66 b69 (neg2 b91)

theorem d4306 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b72 : v 72 := u3x0 (d4301 v h) b41 b63
  have b36 : v 36 := u2x1 (d1876 v h) (neg2 b72)
  have b78 : ¬ v 78 := u2x0 (d1616 v h) (neg2 b72)
  have b75 : ¬ v 75 := u2x1 (d2504 v h) (neg2 b72)
  have b39 : ¬ v 39 := u3x1 (d1821 v h) (neg2 b36) (neg2 b8)
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b68 : v 68 := u4x3 h.g6.c1108 b39 b66 b41
  have b26 : v 26 := u4x1 h.g4.c851 b22 b60 (neg2 b68)
  have b54 : ¬ v 54 := u6x0 (d4257 v h) (neg2 b34) (neg2 b26) b78 (neg2 b33) b63
  have b52 : ¬ v 52 := u5x2 (d4190 v h) (neg2 b6) b54 (neg2 b91) (neg2 b8)
  have b50 : v 50 := u4x0 (d1672 v h) b54 b79 b60
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  exact u4x4 h.g3.c572 (neg2 b43) (neg2 b48) (neg2 b50) (neg2 b55)

theorem d4307 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b41 : v 41 := u6x0 (d4306 v h) (neg2 b34) (neg2 b43) b45 (neg2 b33) b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b48 : ¬ v 48 := u4x3 h.g3.c530 (neg2 b36) (neg2 b41) (neg2 b43)
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b78 : ¬ v 78 := u2x1 (d2300 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b54 : ¬ v 54 := u6x0 (d4257 v h) (neg2 b34) (neg2 b26) b78 (neg2 b33) b63
  have b52 : ¬ v 52 := u5x2 (d4190 v h) (neg2 b6) b54 (neg2 b91) (neg2 b8)
  have b50 : v 50 := u4x0 (d1672 v h) b54 b79 b60
  have b55 : v 55 := u5x2 (d1990 v h) b52 (neg2 b88) b63 b78
  exact u4x4 h.g3.c551 (neg2 b36) (neg2 b41) (neg2 b50) (neg2 b55)

theorem d4308 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 40 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b74 : ¬ v 74 := u4x3 h.g5.c1040 b36 b40 b60
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4309 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ v 45 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b75 : ¬ v 75 := u2x1 (d2864 v h) (neg2 b69)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b41 : v 41 := u11x0 (d1730 v h) (neg2 b19) (neg2 b35) b73 b60 (neg2 b8) (neg2 b6) (neg2 b18) b63 (neg2 b30) (neg2 b29)
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  exact u4x4 h.g3.c530 (neg2 b36) (neg2 b41) (neg2 b43) (neg2 b48)

theorem d4310 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b40 : ¬ v 40 := u5x0 (d4305 v h) (neg2 b43) b45 (neg2 b33) b63
  have b36 : v 36 := u3x0 (d4308 v h) b40 b73
  have b34 : ¬ v 34 := u6x1 (d4307 v h) (neg2 b36) (neg2 b43) b45 (neg2 b33) b63
  have b31 : v 31 := u6x0 (d4309 v h) b34 (neg2 b36) (neg2 b43) b45 b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u5x5 (d4159 v h) b32 b34 b66 b69 (neg2 b91)

theorem d4312 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b76 : ¬ v 76 := u5x0 (d2727 v h) (neg2 b88) (neg2 b91) (neg2 b8) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d4310 v h) b45 (neg2 b33) b63
  have b47 : v 47 := u4x3 (d2033 v h) b43 b60 b76
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b15 : ¬ v 15 := u3x0 (d1803 v h) (neg2 b18) (neg2 b8)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b65 : v 65 := u4x3 h.g5.c973 b31 b63 b34
  have b35 : v 35 := u4x3 h.g5.c975 b31 b63 b34
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  have b19 : v 19 := u4x1 h.g4.c770 b15 b60 (neg2 b65)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  have b56 : ¬ v 56 := u4x3 h.g3.c524 (neg2 b33) (neg2 b35) (neg2 b54)
  exact u7x7 (d1905 v h) b66 (neg2 b19) (neg2 b64) b56 (neg2 b65) b55 (neg2 b54)

theorem d4313 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b76 : ¬ v 76 := u5x0 (d2727 v h) (neg2 b88) (neg2 b91) (neg2 b8) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d4310 v h) b45 (neg2 b33) b63
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x3 (d2033 v h) b43 b60 b76
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u4x0 (d4312 v h) b45 (neg2 b33) b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d1875 v h) b29
  exact u5x5 (d4159 v h) b32 b34 b66 b69 (neg2 b91)

theorem d4314 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b45 : v 45 := u3x0 (d4313 v h) (neg2 b33) b63
  have b75 : ¬ v 75 := u2x1 (d2531 v h) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b47 : v 47 := u5x1 (d4202 v h) (neg2 b6) (neg2 b91) (neg2 b45) (neg2 b8)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b68 : ¬ v 68 := u6x5 (d1551 v h) (neg2 b24) (neg2 b47) (neg2 b45) (neg2 b6) b60
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b32 : v 32 := u4x0 h.g5.c1009 (neg2 b69) b34 b68
  have b29 : v 29 := u2x1 (d1875 v h) (neg2 b69)
  exact u3x3 (d1815 v h) (neg2 b8) (neg2 b32) (neg2 b29)

theorem d4315 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 45 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b46 : ¬ v 46 := u3x1 (d1827 v h) (neg2 b43) (neg2 b8)
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b48 : ¬ v 48 := u4x3 h.g2.c488 (neg2 b29) (neg2 b34) (neg2 b43)
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b75 : v 75 := u5x1 (d2903 v h) b45 (neg2 b88) b63 b48
  have b65 : v 65 := u4x3 h.g6.c1189 b45 b63 b48
  have b68 : v 68 := u4x3 h.g6.c1216 b46 b66 b48
  have b72 : ¬ v 72 := u2x0 (d2504 v h) (neg2 b75)
  have b26 : v 26 := u4x1 (d2567 v h) (neg2 b67) (neg2 b68) (neg2 b75)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b40 : ¬ v 40 := u9x0 (d4103 v h) (neg2 b54) (neg2 b26) (neg2 b75) (neg2 b65) (neg2 b88) b66 (neg2 b91) b63
  have b36 : v 36 := u4x0 h.g5.c1040 b40 b60 (neg2 b74)
  exact u6x6 (d1932 v h) (neg2 b36) (neg2 b74) (neg2 b8) (neg2 b34) b66 (neg2 b29)

theorem d4316 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 43 ∨ v 45 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d4314 v h) b63
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b29 : ¬ v 29 := u5x0 (d4315 v h) (neg2 b34) (neg2 b43) b45 b63
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  have b71 : ¬ v 71 := u4x3 h.g5.c932 b29 b33 b60
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  exact u7x7 (d2243 v h) (neg2 b6) (neg2 b32) b71 (neg2 b35) (neg2 b31) (neg2 b88) (neg2 b34)

theorem d4317 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 43 ∨ v 45 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b34 : ¬ v 34 := u4x0 (d4316 v h) (neg2 b43) b45 b63
  have b33 : ¬ v 33 := u2x0 (d4314 v h) b63
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b73 : ¬ v 73 := u5x0 (d1729 v h) (neg2 b8) (neg2 b88) (neg2 b6) (neg2 b91)
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b36 : ¬ v 36 := u6x2 (d4309 v h) b31 b34 (neg2 b43) b45 b63
  have b69 : v 69 := u5x3 (d3350 v h) b31 b34 (neg2 b88) b63
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b72 : ¬ v 72 := u2x0 (d1876 v h) b36
  have b40 : v 40 := u3x1 (d4308 v h) b36 b73
  have b30 : v 30 := u2x1 (d1881 v h) (neg2 b69)
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b32 : ¬ v 32 := u3x1 (d1815 v h) (neg2 b8) (neg2 b29)
  have b41 : v 41 := u3x1 (d4301 v h) b72 b63
  have b78 : ¬ v 78 := u3x0 (d1732 v h) (neg2 b30) (neg2 b29)
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b68 : v 68 := u4x3 h.g5.c1018 b32 b33 b34
  have b26 : ¬ v 26 := u8x4 (d2229 v h) (neg2 b54) (neg2 b41) (neg2 b40) (neg2 b88) (neg2 b24) b78 b63
  exact u4x4 h.g4.c851 b22 b26 b60 (neg2 b68)

theorem d4318 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : ¬ v 33 := u2x0 (d4314 v h) b63
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b29 : ¬ v 29 := u2x1 (d2134 v h) (neg2 b31)
  have b32 : ¬ v 32 := u4x3 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b31)
  have b70 : v 70 := u4x2 (d1680 v h) b29 b33 b60
  exact u3x3 h.g8.c1433 (neg2 b91) (neg2 b70) b32

theorem d4319 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr z)
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b33 : ¬ v 33 := u2x0 (d4314 v h) b63
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b31 : ¬ v 31 := u2x0 (d4318 v h) b63
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b78 : ¬ v 78 := u2x0 (d1878 v h) b50
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b67 : v 67 := u2x1 h.g8.c1429 (neg2 b91)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b22 : ¬ v 22 := u3x0 (d1808 v h) (neg2 b24) (neg2 b6)
  have b66 : ¬ v 66 := u2x0 (d1874 v h) b22
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b76 : ¬ v 76 := u5x0 (d2727 v h) (neg2 b88) (neg2 b91) (neg2 b8) (neg2 b6)
  have b43 : ¬ v 43 := u4x1 (d4317 v h) b31 b45 b63
  have b75 : ¬ v 75 := u2x0 (d1877 v h) b43
  have b47 : v 47 := u4x3 (d2033 v h) b43 b60 b76
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b48 : v 48 := u5x4 (d2903 v h) b45 b75 (neg2 b88) b63
  have b52 : v 52 := u8x0 (d2062 v h) b63 b60 (neg2 b77) b45 (neg2 b47) (neg2 b88) b50
  have b53 : ¬ v 53 := u4x3 h.g1.c264 (neg2 b6) (neg2 b8) (neg2 b52)
  have b55 : ¬ v 55 := u4x3 h.g3.c586 (neg2 b47) (neg2 b48) (neg2 b54)
  exact u4x4 h.g7.c1325 b53 b66 b55 (neg2 b80)

theorem d4320 (v : Nat → Prop) (h : Inputs v) : v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected z
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b87 : ¬ v 87 := u2x0 h.g7.c1396 b63
  have b8 : v 8 := u2x0 (d4150 v h) b63
  have b89 : ¬ v 89 := u2x0 (d4228 v h) b63
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b90 : ¬ v 90 := u2x0 (d4251 v h) b63
  have b91 : v 91 := u3x1 h.g7.c1420 b90 b92
  have b6 : v 6 := u2x0 (d4300 v h) b63
  have b76 : ¬ v 76 := u5x0 (d2727 v h) (neg2 b88) (neg2 b91) (neg2 b8) (neg2 b6)
  have b79 : ¬ v 79 := u2x0 (d4303 v h) b63
  have b33 : ¬ v 33 := u2x0 (d4314 v h) b63
  have b31 : ¬ v 31 := u2x0 (d4318 v h) b63
  have b70 : ¬ v 70 := u3x1 h.g7.c1408 (neg2 b88) b31
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b50 : ¬ v 50 := u2x0 (d1989 v h) (neg2 b29)
  have b54 : v 54 := u4x1 (d1672 v h) b50 b79 b60
  have b45 : v 45 := u2x0 (d4319 v h) b63
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b47 : v 47 := u5x1 (d4202 v h) (neg2 b6) (neg2 b91) (neg2 b45) (neg2 b8)
  exact u10x10 (d2044 v h) (neg2 b54) b63 b60 b76 b46 (neg2 b45) b43 (neg2 b47) (neg2 b88) (neg2 b29)

theorem d4321 (v : Nat → Prop) (h : Inputs v) : v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected z
  have b63 : v 63 := u1x0 (d4320 v h) 
  exact u2x2 (d1873 v h) (neg2 b63) b15

theorem d4322 (v : Nat → Prop) (h : Inputs v) : v 16 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected z
  have b63 : v 63 := u1x0 (d4320 v h) 
  exact u2x2 (d1879 v h) (neg2 b63) b16

theorem d4323 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected z)
  have b63 : v 63 := u1x0 (d4320 v h) 
  exact u2x2 (d1929 v h) (neg2 b63) (neg2 b66)

theorem d4324 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected z)
  have b63 : v 63 := u1x0 (d4320 v h) 
  exact u2x2 (d2474 v h) (neg2 b63) (neg2 b75)

theorem d4325 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected z)
  have b63 : v 63 := u1x0 (d4320 v h) 
  exact u2x2 (d3062 v h) (neg2 b78) (neg2 b63)

theorem d4326 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected z)
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  exact u3x3 (d1682 v h) (neg2 b69) (neg2 b16) (neg2 b15)

theorem d4327 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected z)
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  exact u3x3 (d1605 v h) (neg2 b72) (neg2 b15) (neg2 b16)

theorem d4329 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected z)
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  exact u2x2 h.g7.c1421 (neg2 b90) b66

theorem d4330 (v : Nat → Prop) (h : Inputs v) : v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected z
  have b90 : ¬ v 90 := u1x0 (d4329 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  exact u3x3 h.g7.c1420 b90 b91 b92

theorem d4331 (v : Nat → Prop) (h : Inputs v) : v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected z
  have b91 : v 91 := u1x0 (d4330 v h) 
  exact u2x2 h.g8.c1429 (neg2 b91) b67

theorem d4332 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ v 45 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b44 : v 44 := u4x0 h.g6.c1177 b47 (neg2 b76) b61
  have b49 : v 49 := u4x3 h.g6.c1206 b45 b47 (neg2 b76)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b18 : ¬ v 18 := u4x1 h.g1.c344 (neg2 b16) (neg2 b44) (neg2 b46)
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4333 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 45 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b89 : ¬ v 89 := u4x0 (d4332 v h) b47 b45 b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b44 : v 44 := u6x5 (d1517 v h) b59 b45 b6 b47 b87
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d4334 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 40 ∨ ¬ v 39 ∨ ¬ v 65 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b36 : ¬ v 36 := u3x2 (d1572 v h) (neg2 b63) (neg2 b37)
  have b7 : ¬ v 7 := u3x2 (d1785 v h) (neg2 b37) (neg2 b39)
  have b18 : ¬ v 18 := u4x1 h.g1.c323 (neg2 b16) (neg2 b37) (neg2 b39)
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4335 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 33 ∨ v 45 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b47 : v 47 := u3x0 (d4333 v h) b45 b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b39 : v 39 := u5x0 (d3507 v h) b32 (neg2 b91) (neg2 b89) (neg2 b63)
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b37 : ¬ v 37 := u4x0 (d4334 v h) b40 (neg2 b39) (neg2 b65)
  have b59 : v 59 := u4x2 h.g5.c1066 b37 b40 b61
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b36 : v 36 := u3x0 (d4308 v h) b40 b73
  exact u3x3 (d1821 v h) (neg2 b36) (neg2 b39) (neg2 b8)

theorem d4336 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  have b39 : ¬ v 39 := u4x0 h.g3.c541 (neg2 b40) (neg2 b46) (neg2 b47)
  exact u4x4 (d3519 v h) b39 b41 (neg2 b91) (neg2 b63)

theorem d4337 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 40 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b36 : ¬ v 36 := u3x2 (d1572 v h) (neg2 b63) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g1.c323 (neg2 b16) (neg2 b18) (neg2 b37)
  have b73 : v 73 := u3x2 (d4308 v h) b36 b40
  exact u3x3 h.g8.c1434 (neg2 b91) (neg2 b73) b39

theorem d4338 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b48 : ¬ v 48 := u4x3 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b79 : ¬ v 79 := u3x1 h.g8.c1436 (neg2 b91) b53
  have b80 : ¬ v 80 := u4x3 h.g7.c1325 b53 b66 b55
  exact u3x3 h.g8.c1448 b78 b79 b80

theorem d4339 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 73 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b38 : v 38 := u3x2 h.g7.c1409 (neg2 b88) (neg2 b73)
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b52 : v 52 := u3x2 h.g7.c1411 (neg2 b88) (neg2 b79)
  exact u4x4 h.g3.c558 (neg2 b38) (neg2 b39) (neg2 b52) (neg2 b53)

theorem d4340 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 59 ∨ ¬ v 88 ∨ ¬ v 33 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b40 : ¬ v 40 := u4x0 (d4336 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b37 : ¬ v 37 := u3x0 (d4337 v h) b40 (neg2 b18)
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b54 : ¬ v 54 := u4x0 (d4338 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b79 : ¬ v 79 := u3x0 (d4339 v h) (neg2 b73) (neg2 b88)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b50 : v 50 := u4x0 (d1672 v h) b54 b79 b60
  have b51 : v 51 := u4x0 h.g6.c1283 b54 b59 (neg2 b80)
  exact u3x3 (d2263 v h) (neg2 b63) (neg2 b50) (neg2 b51)

theorem d4341 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  have b39 : ¬ v 39 := u4x2 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b40)
  exact u4x4 (d3519 v h) b39 b41 (neg2 b91) (neg2 b63)

theorem d4342 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 80 ∨ v 43 ∨ v 46 ∨ ¬ v 32 ∨ v 76 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b53 : ¬ v 53 := u4x2 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b54)
  have b55 : ¬ v 55 := u7x3 (d1676 v h) b43 b76 b46 b66 (neg2 b54) b60
  exact u4x4 h.g7.c1325 b53 b66 b55 (neg2 b80)

theorem d4343 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 45 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b47 : v 47 := u3x0 (d4333 v h) b45 b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b89 : ¬ v 89 := u4x0 (d4335 v h) (neg2 b33) b45 b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b34 : ¬ v 34 := u5x0 (d4340 v h) b59 (neg2 b88) (neg2 b33) (neg2 b47)
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b37 : ¬ v 37 := u3x0 (d4337 v h) b40 (neg2 b18)
  have b61 : v 61 := u4x3 h.g5.c1066 b37 b40 b59
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b79 : ¬ v 79 := u3x0 (d4339 v h) (neg2 b73) (neg2 b88)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b54 : ¬ v 54 := u7x0 (d4342 v h) (neg2 b80) b43 b46 (neg2 b32) b76 (neg2 b33)
  have b50 : v 50 := u4x0 (d1672 v h) b54 b79 b60
  have b51 : v 51 := u4x0 h.g6.c1283 b54 b59 (neg2 b80)
  exact u3x3 (d2263 v h) (neg2 b63) (neg2 b50) (neg2 b51)

theorem d4344 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 34 ∨ ¬ v 89 ∨ v 33 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  have b32 : v 32 := u5x1 (d3507 v h) b39 (neg2 b91) (neg2 b89) (neg2 b63)
  have b41 : v 41 := u4x1 (d3519 v h) b39 (neg2 b91) (neg2 b63)
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b38 : v 38 := u3x2 h.g7.c1417 (neg2 b89) (neg2 b74)
  have b31 : ¬ v 31 := u4x0 h.g2.c476 (neg2 b34) (neg2 b38) (neg2 b41)
  have b30 : v 30 := u5x1 (d3140 v h) b31 b6 b61 b33
  have b18 : ¬ v 18 := u4x1 h.g1.c302 (neg2 b16) (neg2 b30) (neg2 b32)
  have b20 : ¬ v 20 := u4x1 h.g1.c304 (neg2 b16) (neg2 b30) (neg2 b34)
  exact u4x4 h.g4.c821 b18 (neg2 b63) b20 (neg2 b65)

theorem d4345 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 46 ∨ v 61 ∨ ¬ v 65 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b40 : ¬ v 40 := u4x1 h.g3.c541 (neg2 b39) (neg2 b46) (neg2 b47)
  have b37 : ¬ v 37 := u4x0 (d4334 v h) b40 (neg2 b39) (neg2 b65)
  have b59 : v 59 := u4x2 h.g5.c1066 b37 b40 b61
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b36 : v 36 := u3x0 (d4308 v h) b40 b73
  exact u3x3 (d1821 v h) (neg2 b36) (neg2 b39) (neg2 b8)

theorem d4346 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 45 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b33 : ¬ v 33 := u3x0 (d4343 v h) b45 b6
  have b47 : v 47 := u3x0 (d4333 v h) b45 b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b77 : ¬ v 77 := u3x1 h.g7.c1418 (neg2 b89) b45
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b39 : ¬ v 39 := u5x0 (d4345 v h) (neg2 b46) b61 (neg2 b65) (neg2 b47)
  have b32 : v 32 := u5x1 (d3507 v h) b39 (neg2 b91) (neg2 b89) (neg2 b63)
  have b34 : ¬ v 34 := u5x1 (d4344 v h) b39 (neg2 b89) b33 b6
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b29 : ¬ v 29 := u3x2 (d2061 v h) (neg2 b63) (neg2 b30)
  have b18 : ¬ v 18 := u4x1 h.g1.c302 (neg2 b16) (neg2 b30) (neg2 b32)
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4347 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 39 ∨ v 43 ∨ v 46 ∨ ¬ v 40 ∨ ¬ v 80 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b55 : ¬ v 55 := u7x3 (d1676 v h) b43 b76 b46 b66 (neg2 b54) b60
  have b53 : ¬ v 53 := u4x2 h.g3.c562 (neg2 b39) (neg2 b40) (neg2 b54)
  exact u4x4 h.g7.c1325 b53 b66 b55 (neg2 b80)

theorem d4348 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 79 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr z))
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b50 : v 50 := u4x0 (d1672 v h) b54 b79 b60
  have b51 : v 51 := u4x0 h.g6.c1283 b54 b59 (neg2 b80)
  exact u3x3 (d2263 v h) (neg2 b63) (neg2 b50) (neg2 b51)

theorem d4349 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 12 ∨ ¬ v 80 ∨ v 76 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b41 : ¬ v 41 := u4x1 h.g3.c544 (neg2 b40) (neg2 b47) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b39 : v 39 := u4x0 (d3519 v h) b41 (neg2 b91) (neg2 b63)
  exact u7x7 (d4347 v h) (neg2 b54) (neg2 b39) b43 b46 (neg2 b40) (neg2 b80) b76

theorem d4350 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 12 ∨ v 79 ∨ v 76 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b46 : v 46 := u7x0 (d4349 v h) (neg2 b40) (neg2 b54) (neg2 b12) (neg2 b80) b76 (neg2 b47)
  have b39 : ¬ v 39 := u4x0 h.g3.c541 (neg2 b40) (neg2 b46) (neg2 b47)
  have b53 : ¬ v 53 := u4x2 h.g3.c583 (neg2 b46) (neg2 b47) (neg2 b54)
  have b41 : v 41 := u4x1 (d3519 v h) b39 (neg2 b91) (neg2 b63)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  exact u5x5 (d4143 v h) (neg2 b55) (neg2 b40) (neg2 b41) b79 (neg2 b12)

theorem d4351 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b47 : v 47 := u3x0 (d4333 v h) b45 b6
  have b33 : ¬ v 33 := u3x0 (d4343 v h) b45 b6
  have b89 : ¬ v 89 := u3x0 (d4346 v h) b45 b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b76 : ¬ v 76 := u3x1 h.g7.c1410 (neg2 b88) b45
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b70 : v 70 := u6x1 (d1681 v h) b33 b59 (neg2 b16) (neg2 b15) b60
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b29 : ¬ v 29 := u4x2 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b32)
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b35 : v 35 := u4x3 h.g5.c933 b29 b33 b60
  have b61 : v 61 := u4x3 h.g5.c961 b30 b33 (neg2 b70)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b54 : v 54 := u3x0 (d4348 v h) b79 b59
  have b40 : ¬ v 40 := u6x0 (d4350 v h) (neg2 b54) (neg2 b12) b79 b76 (neg2 b47)
  have b37 : ¬ v 37 := u3x0 (d4337 v h) b40 (neg2 b18)
  have b36 : v 36 := u6x1 (d4149 v h) b40 (neg2 b32) (neg2 b35) b72 (neg2 b91)
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b39 : ¬ v 39 := u4x3 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b36)
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u3x3 h.g8.c1434 (neg2 b91) (neg2 b73) b39

theorem d4352 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 89 ∨ v 47 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b5 : ¬ v 5 := u3x1 (d1790 v h) (neg2 b44) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b44)
  have b62 : ¬ v 62 := u3x1 h.g7.c1413 (neg2 b89) b5
  exact u4x4 h.g6.c1147 b43 b47 b60 b62

theorem d4353 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 47 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b45 : v 45 := u2x0 (d4351 v h) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b44 : ¬ v 44 := u4x0 (d4352 v h) (neg2 b89) b47 (neg2 b45)
  have b48 : v 48 := u4x2 h.g6.c1180 b44 b47 b61
  have b59 : v 59 := u4x2 h.g6.c1174 b44 b47 b61
  have b76 : ¬ v 76 := u4x2 h.g6.c1177 b44 b47 b61
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b20 : ¬ v 20 := u4x1 h.g1.c341 (neg2 b15) (neg2 b43) (neg2 b48)
  exact u4x4 h.g4.c821 b18 (neg2 b63) b20 (neg2 b65)

theorem d4354 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 80 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b41 : ¬ v 41 := u4x3 h.g2.c481 (neg2 b33) (neg2 b34) (neg2 b40)
  have b55 : ¬ v 55 := u4x3 h.g3.c523 (neg2 b33) (neg2 b34) (neg2 b54)
  have b39 : v 39 := u4x0 (d3519 v h) b41 (neg2 b91) (neg2 b63)
  have b53 : v 53 := u4x0 h.g7.c1325 b66 b55 (neg2 b80)
  exact u4x4 h.g3.c562 (neg2 b39) (neg2 b40) (neg2 b53) (neg2 b54)

theorem d4355 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 54 ∨ v 79 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b34 : ¬ v 34 := u5x0 (d4354 v h) (neg2 b40) (neg2 b54) (neg2 b80) (neg2 b33)
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b39 : ¬ v 39 := u4x2 h.g2.c478 (neg2 b32) (neg2 b33) (neg2 b40)
  have b53 : ¬ v 53 := u4x2 h.g3.c520 (neg2 b32) (neg2 b33) (neg2 b54)
  have b41 : v 41 := u4x1 (d3519 v h) b39 (neg2 b91) (neg2 b63)
  have b55 : v 55 := u4x2 h.g7.c1325 b53 b66 (neg2 b80)
  exact u5x5 (d4143 v h) (neg2 b55) (neg2 b40) (neg2 b41) b79 (neg2 b12)

theorem d4356 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 33 ∨ v 59 ∨ ¬ v 88 ∨ v 47 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b79 : ¬ v 79 := u5x0 (d2182 v h) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)
  have b43 : ¬ v 43 := u4x2 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b46)
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  have b54 : v 54 := u3x0 (d4348 v h) b79 b59
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b12 : v 12 := u7x3 (d2778 v h) b47 b44 b43 (neg2 b88) b60 (neg2 b91)
  have b40 : ¬ v 40 := u5x0 (d4355 v h) (neg2 b12) (neg2 b54) b79 (neg2 b33)
  have b37 : ¬ v 37 := u3x0 (d4337 v h) b40 (neg2 b18)
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b42 : v 42 := u4x3 h.g5.c1068 b37 b40 b59
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  exact u5x5 (d1566 v h) (neg2 b88) (neg2 b73) (neg2 b76) (neg2 b42) (neg2 b49)

theorem d4357 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 59 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b43 : v 43 := u4x0 (d2033 v h) b60 b76 b47
  have b44 : v 44 := u4x0 h.g6.c1175 b47 b59 (neg2 b77)
  exact u4x4 h.g1.c337 (neg2 b15) (neg2 b16) (neg2 b43) (neg2 b44)

theorem d4358 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b45 : v 45 := u2x0 (d4351 v h) b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b89 : ¬ v 89 := u3x0 (d4353 v h) b47 b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b76 : v 76 := u3x0 (d4357 v h) b59 b47
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b33 : ¬ v 33 := u6x1 (d4356 v h) (neg2 b76) b59 (neg2 b88) b47 (neg2 b45)
  have b70 : ¬ v 70 := u5x0 (d4108 v h) (neg2 b45) (neg2 b46) (neg2 b88) (neg2 b91)
  exact u6x6 (d1681 v h) b33 b70 b59 (neg2 b16) (neg2 b15) b60

theorem d4359 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 89 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b69 : ¬ v 69 := u1x0 (d4326 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b47 : v 47 := u2x0 (d4358 v h) b6
  have b45 : v 45 := u2x0 (d4351 v h) b6
  have b31 : ¬ v 31 := u4x0 h.g2.c496 (neg2 b33) (neg2 b45) (neg2 b47)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b70 : v 70 := u3x1 h.g8.c1445 b69 b71
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b39 : v 39 := u7x0 (d2463 v h) (neg2 b45) (neg2 b48) b72 b66 (neg2 b89) (neg2 b91)
  have b37 : ¬ v 37 := u4x0 (d4334 v h) b40 (neg2 b39) (neg2 b65)
  have b59 : v 59 := u4x2 h.g5.c1066 b37 b40 b61
  have b73 : ¬ v 73 := u4x2 h.g5.c1069 b37 b40 b61
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b36 : v 36 := u3x0 (d4308 v h) b40 b73
  exact u3x3 (d1821 v h) (neg2 b36) (neg2 b39) (neg2 b8)

theorem d4360 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 89 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr z))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b33 : ¬ v 33 := u3x0 (d4359 v h) (neg2 b89) b6
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b47 : v 47 := u2x0 (d4358 v h) b6
  have b45 : v 45 := u2x0 (d4351 v h) b6
  have b39 : ¬ v 39 := u5x0 (d4345 v h) (neg2 b46) b61 (neg2 b65) (neg2 b47)
  have b32 : v 32 := u5x1 (d3507 v h) b39 (neg2 b91) (neg2 b89) (neg2 b63)
  have b34 : ¬ v 34 := u5x1 (d4344 v h) b39 (neg2 b89) b33 b6
  have b31 : ¬ v 31 := u4x0 h.g2.c495 (neg2 b32) (neg2 b45) (neg2 b46)
  have b30 : v 30 := u4x0 h.g5.c964 b33 b34 b61
  have b35 : v 35 := u4x3 h.g5.c993 b31 b33 b34
  have b18 : ¬ v 18 := u4x1 h.g1.c302 (neg2 b16) (neg2 b30) (neg2 b32)
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b13 : ¬ v 13 := u3x0 (d1782 v h) (neg2 b30) (neg2 b35)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4361 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 48 ∨ v 33 ∨ v 61 ∨ ¬ v 89 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b30 : v 30 := u4x0 h.g5.c958 b33 b59 b61
  have b70 : v 70 := u6x1 (d1681 v h) b33 b59 (neg2 b16) (neg2 b15) b60
  have b29 : ¬ v 29 := u3x2 (d2061 v h) (neg2 b63) (neg2 b30)
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  exact u4x4 h.g0.c119 (neg2 b5) (neg2 b11) (neg2 b45) (neg2 b48)

theorem d4362 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b45 : v 45 := u2x0 (d4351 v h) b6
  have b61 : ¬ v 61 := u3x1 h.g7.c1414 (neg2 b89) b6
  have b33 : ¬ v 33 := u3x0 (d4359 v h) (neg2 b89) b6
  have b46 : ¬ v 46 := u3x0 (d4360 v h) (neg2 b89) b6
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b59 : v 59 := u6x0 (d4361 v h) (neg2 b48) b33 b61 (neg2 b89) (neg2 b45)
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b14 : v 14 := u3x0 (d1860 v h) (neg2 b59) b6
  have b31 : ¬ v 31 := u5x0 (d4184 v h) (neg2 b91) b33 (neg2 b89) (neg2 b8)
  have b64 : ¬ v 64 := u4x3 (d2285 v h) (neg2 b63) (neg2 b14) (neg2 b8)
  have b71 : ¬ v 71 := u3x1 h.g7.c1416 (neg2 b89) b31
  have b35 : v 35 := u4x3 h.g5.c987 b31 b33 b64
  exact u5x5 (d4210 v h) (neg2 b14) (neg2 b35) b71 (neg2 b91) (neg2 b8)

theorem d4363 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b67 : v 67 := u1x0 (d4331 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b47 : v 47 := u2x0 (d4358 v h) b6
  have b45 : v 45 := u2x0 (d4351 v h) b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b89 : ¬ v 89 := u2x0 (d4362 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b28 : v 28 := u5x2 (d2360 v h) (neg2 b67) b26 (neg2 b15) (neg2 b16)
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b37 : ¬ v 37 := u3x0 (d4337 v h) b40 (neg2 b18)
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b42 : v 42 := u4x3 h.g5.c1068 b37 b40 b59
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b38 : ¬ v 38 := u4x2 h.g2.c414 (neg2 b24) (neg2 b28) (neg2 b42)
  exact u3x3 h.g7.c1409 (neg2 b88) (neg2 b73) b38

theorem d4364 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b40 : v 40 := u2x0 (d4363 v h) b6
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b89 : ¬ v 89 := u2x0 (d4362 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b47 : v 47 := u2x0 (d4358 v h) b6
  have b34 : ¬ v 34 := u5x0 (d4340 v h) b59 (neg2 b88) (neg2 b33) (neg2 b47)
  have b32 : ¬ v 32 := u4x1 (d4341 v h) (neg2 b40) (neg2 b33) (neg2 b47)
  exact u4x4 (d3496 v h) b32 b34 (neg2 b91) (neg2 b63)

theorem d4365 (v : Nat → Prop) (h : Inputs v) : v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected z
  have b67 : v 67 := u1x0 (d4331 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b87 : ¬ v 87 := u2x0 (d1886 v h) b6
  have b45 : v 45 := u2x0 (d4351 v h) b6
  have b47 : v 47 := u2x0 (d4358 v h) b6
  have b89 : ¬ v 89 := u2x0 (d4362 v h) b6
  have b88 : v 88 := u3x1 h.g7.c1395 b87 b89
  have b64 : v 64 := u2x1 h.g7.c1404 (neg2 b88)
  have b24 : v 24 := u3x2 h.g7.c1407 (neg2 b88) (neg2 b67)
  have b59 : ¬ v 59 := u3x1 h.g7.c1406 (neg2 b88) b6
  have b18 : v 18 := u3x2 h.g8.c1432 (neg2 b91) (neg2 b64)
  have b26 : ¬ v 26 := u4x1 h.g2.c433 (neg2 b24) (neg2 b45) (neg2 b47)
  have b28 : v 28 := u5x2 (d2360 v h) (neg2 b67) b26 (neg2 b15) (neg2 b16)
  have b33 : ¬ v 33 := u2x0 (d4364 v h) b6
  have b70 : v 70 := u6x1 (d1681 v h) b33 b59 (neg2 b16) (neg2 b15) b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  have b35 : ¬ v 35 := u4x3 h.g1.c393 (neg2 b24) (neg2 b28) (neg2 b31)
  exact u4x4 h.g5.c960 b30 b33 b59 b35

theorem d4367 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 65 ∨ ¬ v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b7 : ¬ v 7 := u3x1 (d1791 v h) (neg2 b44) (neg2 b46)
  have b18 : ¬ v 18 := u4x1 h.g1.c344 (neg2 b16) (neg2 b44) (neg2 b46)
  have b13 : ¬ v 13 := u3x1 (d1794 v h) (neg2 b44) (neg2 b49)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4368 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 65 ∨ ¬ v 46 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b43 : ¬ v 43 := u3x0 (d1827 v h) (neg2 b46) (neg2 b8)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b11 : ¬ v 11 := u3x1 (d1769 v h) (neg2 b20) (neg2 b16)
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d4369 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 47 ∨ v 45 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b76 : v 76 := u3x0 (d4357 v h) b59 b47
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b65 : v 65 := u4x3 h.g6.c1204 b45 b47 (neg2 b76)
  have b49 : v 49 := u4x3 h.g6.c1206 b45 b47 (neg2 b76)
  have b44 : ¬ v 44 := u4x0 (d4367 v h) (neg2 b49) (neg2 b65) (neg2 b46)
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b8 : ¬ v 8 := u4x0 (d4368 v h) (neg2 b65) (neg2 b46) b47
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b20 : ¬ v 20 := u3x0 (d1805 v h) (neg2 b12) (neg2 b15)
  have b18 : v 18 := u4x0 h.g4.c821 (neg2 b63) b20 (neg2 b65)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b43 : ¬ v 43 := u4x2 h.g1.c339 (neg2 b15) (neg2 b18) (neg2 b46)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b11) (neg2 b6) (neg2 b12)
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d4370 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 45 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b59 : v 59 := u4x0 (d4369 v h) b47 b45 b88
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b65 : v 65 := u4x3 h.g6.c1201 b45 b47 b64
  have b77 : ¬ v 77 := u4x3 h.g6.c1202 b45 b47 b64
  have b46 : ¬ v 46 := u4x2 (d4368 v h) (neg2 b8) (neg2 b65) b47
  have b76 : v 76 := u3x1 h.g8.c1447 b75 b77
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d4371 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 5 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr z))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b36 : ¬ v 36 := u3x2 (d1572 v h) (neg2 b63) (neg2 b37)
  have b38 : ¬ v 38 := u3x1 (d1784 v h) (neg2 b37) (neg2 b5)
  have b73 : v 73 := u3x2 (d4308 v h) b36 b40
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b65 : v 65 := u4x3 h.g6.c1096 b38 b40 (neg2 b73)
  exact u4x4 (d4334 v h) (neg2 b37) b40 (neg2 b39) (neg2 b65)

theorem d4372 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 61 ∨ v 7 ∨ ¬ v 5 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b36 : ¬ v 36 := u4x2 h.g1.c318 (neg2 b15) (neg2 b18) (neg2 b39)
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  exact u3x3 (d1853 v h) (neg2 b62) b7 b11

theorem d4373 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 18 ∨ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b20 : ¬ v 20 := u3x0 (d1805 v h) (neg2 b12) (neg2 b15)
  have b11 : ¬ v 11 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b12)
  have b21 : v 21 := u4x3 h.g4.c822 b18 (neg2 b63) b20
  have b13 : v 13 := u3x2 (d1854 v h) b7 b11
  exact u3x3 (d1770 v h) (neg2 b13) (neg2 b21) (neg2 b16)

theorem d4374 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 59 ∨ ¬ v 33 ∨ v 45 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b47 : v 47 := u3x0 (d4370 v h) b45 b88
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  have b7 : ¬ v 7 := u6x4 (d3529 v h) (neg2 b33) (neg2 b5) b89 (neg2 b63) (neg2 b48)
  have b37 : ¬ v 37 := u3x0 (d4371 v h) (neg2 b5) b40
  have b61 : v 61 := u4x3 h.g5.c1066 b37 b40 b59
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b18 : ¬ v 18 := u6x0 (d4372 v h) (neg2 b39) (neg2 b61) b7 (neg2 b5) b40
  have b12 : ¬ v 12 := u4x0 (d4373 v h) b18 b7 (neg2 b5)
  have b8 : v 8 := u3x2 (d1871 v h) (neg2 b61) b12
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  have b65 : v 65 := u4x3 h.g6.c1096 b38 b40 (neg2 b73)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4375 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr z)
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b36 : ¬ v 36 := u3x2 (d1572 v h) (neg2 b63) (neg2 b37)
  have b18 : ¬ v 18 := u3x2 (d4337 v h) (neg2 b37) b40
  have b5 : ¬ v 5 := u3x1 (d4371 v h) (neg2 b37) b40
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  exact u3x3 (d1838 v h) b5 (neg2 b62) b64

theorem d4376 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 33 ∨ v 45 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b47 : v 47 := u3x0 (d4370 v h) b45 b88
  have b46 : v 46 := u5x0 (d4374 v h) b59 (neg2 b33) b45 b88
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b34 : v 34 := u4x1 (d3496 v h) b32 (neg2 b91) (neg2 b63)
  have b40 : ¬ v 40 := u4x0 (d4336 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b54 : ¬ v 54 := u4x0 (d4338 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b79 : v 79 := u3x1 (d4348 v h) b54 b59
  have b53 : v 53 := u3x2 h.g8.c1436 (neg2 b91) (neg2 b79)
  have b37 : ¬ v 37 := u2x0 (d4375 v h) b40
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b42 : v 42 := u4x3 h.g5.c1068 b37 b40 b59
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b56 : ¬ v 56 := u4x3 h.g3.c564 (neg2 b39) (neg2 b42) (neg2 b53)
  have b50 : v 50 := u4x0 h.g6.c1260 b54 (neg2 b79) b56
  have b51 : v 51 := u4x0 h.g7.c1284 b54 b59 b56
  exact u3x3 (d2263 v h) (neg2 b63) (neg2 b50) (neg2 b51)

theorem d4377 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 40 ∨ v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr z))
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b74 : v 74 := u3x2 h.g8.c1446 b72 b73
  have b36 : v 36 := u3x0 (d4308 v h) b40 b73
  have b38 : v 38 := u4x0 h.g6.c1094 b40 b64 (neg2 b74)
  exact u3x3 (d1820 v h) (neg2 b38) (neg2 b36) (neg2 b6)

theorem d4378 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 33 ∨ v 45 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b59 : v 59 := u4x0 (d4376 v h) (neg2 b33) b45 b88
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b47 : v 47 := u3x0 (d4370 v h) b45 b88
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b77 : v 77 := u3x2 h.g8.c1447 b75 b76
  have b34 : ¬ v 34 := u4x1 h.g2.c502 (neg2 b33) (neg2 b47) (neg2 b48)
  have b89 : ¬ v 89 := u3x0 h.g7.c1418 (neg2 b77) b45
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b7 : ¬ v 7 := u3x2 (d3880 v h) (neg2 b87) (neg2 b8)
  have b73 : v 73 := u3x0 (d4377 v h) b40 b64
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  have b65 : v 65 := u4x3 h.g6.c1096 b38 b40 (neg2 b73)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4379 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 45 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b47 : v 47 := u3x0 (d4370 v h) b45 b88
  have b59 : v 59 := u4x0 (d4376 v h) (neg2 b33) b45 b88
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b46 : v 46 := u4x0 (d4378 v h) (neg2 b33) b45 b88
  have b32 : ¬ v 32 := u4x0 h.g2.c499 (neg2 b33) (neg2 b46) (neg2 b47)
  have b34 : v 34 := u4x1 (d3496 v h) b32 (neg2 b91) (neg2 b63)
  have b40 : ¬ v 40 := u4x0 (d4336 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b54 : ¬ v 54 := u4x0 (d4338 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b37 : ¬ v 37 := u2x0 (d4375 v h) b40
  have b73 : v 73 := u3x0 (d4377 v h) b40 b64
  have b52 : ¬ v 52 := u5x2 (d4190 v h) (neg2 b6) b54 (neg2 b91) (neg2 b8)
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b42 : v 42 := u4x3 h.g5.c1071 b37 b40 (neg2 b73)
  have b80 : ¬ v 80 := u4x3 h.g7.c1310 b52 b54 b64
  have b56 : v 56 := u4x3 h.g7.c1311 b52 b54 b64
  have b79 : v 79 := u3x1 h.g8.c1448 b78 b80
  have b53 : ¬ v 53 := u4x2 h.g3.c564 (neg2 b39) (neg2 b42) (neg2 b56)
  exact u3x3 h.g8.c1436 (neg2 b91) (neg2 b79) b53

theorem d4380 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 70 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  have b29 : ¬ v 29 := u4x2 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b32)
  have b61 : v 61 := u4x3 h.g5.c961 b30 b33 (neg2 b70)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d4382 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 18 ∨ v 7 ∨ ¬ v 32 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b31 : ¬ v 31 := u4x2 h.g0.c201 (neg2 b6) (neg2 b8) (neg2 b32)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b65 : v 65 := u4x3 h.g5.c985 b31 b33 b64
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4384 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 70 ∨ v 33 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b29 : ¬ v 29 := u4x2 h.g1.c297 (neg2 b15) (neg2 b18) (neg2 b32)
  have b5 : ¬ v 5 := u5x2 (d4380 v h) (neg2 b18) b7 (neg2 b70) b33
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b87 : ¬ v 87 := u2x0 (d1885 v h) b5
  have b89 : ¬ v 89 := u3x0 h.g7.c1413 (neg2 b62) b5
  exact u3x3 h.g7.c1395 b87 b88 b89

theorem d4386 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 59 ∨ v 33 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b70 : v 70 := u6x1 (d1681 v h) b33 b59 (neg2 b16) (neg2 b15) b60
  have b18 : ¬ v 18 := u4x0 (d4384 v h) (neg2 b70) b33 b88
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  have b7 : ¬ v 7 := u7x6 (d3532 v h) (neg2 b91) b59 b33 (neg2 b5) b89 (neg2 b63)
  have b12 : ¬ v 12 := u4x0 (d4373 v h) b18 b7 (neg2 b5)
  have b8 : ¬ v 8 := u5x0 (d4382 v h) b18 b7 (neg2 b32) b33
  have b14 : v 14 := u3x0 (d1872 v h) b12 b8
  have b13 : ¬ v 13 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b14)
  have b21 : ¬ v 21 := u3x0 (d1806 v h) (neg2 b14) (neg2 b15)
  have b11 : v 11 := u3x1 (d1854 v h) b7 b13
  have b20 : v 20 := u4x2 h.g4.c813 b18 b66 b21
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4387 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 11 ∨ ¬ v 32 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b29 : ¬ v 29 := u3x2 (d2061 v h) (neg2 b63) (neg2 b30)
  have b7 : ¬ v 7 := u3x0 (d1779 v h) (neg2 b32) (neg2 b30)
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  exact u3x3 (d1853 v h) (neg2 b62) b7 b11

theorem d4388 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 33 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b70 : v 70 := u6x1 (d1681 v h) b33 b59 (neg2 b16) (neg2 b15) b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b18 : ¬ v 18 := u4x0 (d4384 v h) (neg2 b70) b33 b88
  have b89 : v 89 := u4x0 (d4386 v h) b59 b33 b88
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b12 : ¬ v 12 := u3x1 (d1805 v h) (neg2 b20) (neg2 b15)
  have b11 : ¬ v 11 := u3x1 (d1769 v h) (neg2 b20) (neg2 b16)
  have b30 : ¬ v 30 := u4x0 (d4387 v h) b11 (neg2 b32) b33
  have b61 : v 61 := u4x3 h.g5.c961 b30 b33 (neg2 b70)
  have b8 : v 8 := u3x2 (d1871 v h) (neg2 b61) b12
  have b62 : v 62 := u6x2 (d3159 v h) (neg2 b32) (neg2 b6) (neg2 b89) b33 (neg2 b8)
  exact u4x4 (d1740 v h) (neg2 b62) b11 (neg2 b8) (neg2 b6)

theorem d4389 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 64 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b69 : ¬ v 69 := u1x0 (d4326 v h) 
  have b29 : v 29 := u4x0 (d1680 v h) b33 b70 b60
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b31 : ¬ v 31 := u2x0 (d2134 v h) (neg2 b29)
  exact u4x4 h.g5.c986 b31 b33 b64 (neg2 b71)

theorem d4390 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b59 : v 59 := u3x0 (d4388 v h) b33 b88
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b70 : v 70 := u3x0 (d4389 v h) b64 b33
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b29 : ¬ v 29 := u3x2 (d1815 v h) (neg2 b8) (neg2 b32)
  have b7 : v 7 := u5x2 (d4382 v h) (neg2 b8) b18 (neg2 b32) b33
  have b62 : v 62 := u4x3 h.g5.c931 b29 b33 b60
  have b5 : ¬ v 5 := u4x0 h.g0.c12 (neg2 b7) (neg2 b6) (neg2 b8)
  exact u3x3 (d1838 v h) b5 (neg2 b62) b64

theorem d4391 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 18 ∨ v 32 ∨ v 59 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b69 : ¬ v 69 := u1x0 (d4326 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b34 : v 34 := u4x1 (d3496 v h) b32 (neg2 b91) (neg2 b63)
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b48 : ¬ v 48 := u6x5 (d3286 v h) (neg2 b71) (neg2 b45) (neg2 b89) b32 b66
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b46 : v 46 := u5x0 (d2163 v h) (neg2 b91) b75 b48 b66
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b12 : ¬ v 12 := u4x1 h.g0.c203 (neg2 b6) (neg2 b31) (neg2 b34)
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  exact u4x4 h.g6.c1174 b44 b47 b59 b61

theorem d4392 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 34 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b76 : ¬ v 76 := u3x1 h.g8.c1435 (neg2 b91) b46
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b47 : v 47 := u4x3 (d2033 v h) b43 b60 b76
  exact u4x4 h.g2.c502 (neg2 b33) (neg2 b34) (neg2 b47) (neg2 b48)

theorem d4393 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 44 ∨ ¬ v 5 ∨ v 7 ∨ v 8 ∨ v 59 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b61 : v 61 := u4x3 h.g6.c1174 b44 b47 b59
  have b11 : v 11 := u3x2 (d1853 v h) (neg2 b62) b7
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d4394 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 32 ∨ v 59 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b34 : v 34 := u4x1 (d3496 v h) b32 (neg2 b91) (neg2 b63)
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d4391 v h) (neg2 b18) b32 b59 b88
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b47 : v 47 := u7x0 (d4393 v h) b44 (neg2 b5) b7 b8 b59 b43
  have b40 : ¬ v 40 := u4x0 (d4336 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b37 : ¬ v 37 := u2x0 (d4375 v h) b40
  have b61 : v 61 := u4x3 h.g5.c1066 b37 b40 b59
  have b39 : ¬ v 39 := u6x1 (d4372 v h) (neg2 b18) (neg2 b61) b7 (neg2 b5) b40
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b73 : ¬ v 73 := u3x1 h.g8.c1434 (neg2 b91) b39
  exact u3x3 h.g8.c1446 b72 b73 b74

theorem d4395 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 18 ∨ ¬ v 71 ∨ ¬ v 34 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b65 : v 65 := u2x1 h.g7.c1412 (neg2 b89)
  have b31 : v 31 := u3x2 h.g7.c1416 (neg2 b89) (neg2 b71)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  have b47 : ¬ v 47 := u4x3 h.g2.c496 (neg2 b31) (neg2 b33) (neg2 b45)
  have b12 : ¬ v 12 := u4x1 h.g0.c203 (neg2 b6) (neg2 b31) (neg2 b34)
  have b11 : ¬ v 11 := u3x1 (d1769 v h) (neg2 b20) (neg2 b16)
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  exact u6x6 (d3758 v h) (neg2 b45) (neg2 b49) b12 b11 (neg2 b6) b47

theorem d4396 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 59 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b69 : ¬ v 69 := u1x0 (d4326 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b70 : ¬ v 70 := u3x1 h.g8.c1433 (neg2 b91) b32
  have b34 : v 34 := u4x1 (d3496 v h) b32 (neg2 b91) (neg2 b63)
  have b71 : v 71 := u3x2 h.g8.c1445 b69 b70
  have b46 : v 46 := u3x0 (d4392 v h) (neg2 b34) b88
  have b18 : ¬ v 18 := u4x0 (d4394 v h) b32 b59 b88
  have b8 : ¬ v 8 := u4x1 h.g1.c243 (neg2 b6) (neg2 b45) (neg2 b46)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b89 : ¬ v 89 := u5x0 (d4395 v h) b18 (neg2 b71) (neg2 b34) b88
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  have b44 : ¬ v 44 := u3x0 (d1790 v h) (neg2 b5) (neg2 b45)
  have b7 : ¬ v 7 := u4x1 h.g0.c117 (neg2 b5) (neg2 b45) (neg2 b46)
  have b12 : ¬ v 12 := u4x0 (d4373 v h) b18 b7 (neg2 b5)
  have b39 : v 39 := u9x0 (d2939 v h) (neg2 b34) (neg2 b33) b64 b59 (neg2 b91) b72 b66 (neg2 b5)
  have b47 : v 47 := u7x0 (d4393 v h) b44 (neg2 b5) b7 b8 b59 b43
  have b61 : ¬ v 61 := u3x0 (d1871 v h) b12 b8
  have b40 : ¬ v 40 := u4x0 (d4336 v h) (neg2 b34) (neg2 b33) (neg2 b47)
  have b65 : v 65 := u6x2 (d2322 v h) b40 b64 (neg2 b5) b61 b59
  exact u5x5 (d4345 v h) (neg2 b39) (neg2 b46) b61 (neg2 b65) (neg2 b47)

theorem d4397 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 89 ∨ ¬ v 18 ∨ v 59 ∨ ¬ v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b44 : ¬ v 44 := u4x0 (d4352 v h) (neg2 b89) b47 (neg2 b45)
  have b5 : v 5 := u3x2 h.g7.c1413 (neg2 b89) (neg2 b62)
  exact u7x7 (d4393 v h) b47 b44 (neg2 b5) b7 b8 b59 b43

theorem d4398 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 8 ∨ v 59 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b32 : v 32 := u3x0 (d4396 v h) b59 b88
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b37 : ¬ v 37 := u2x0 (d4375 v h) b40
  have b61 : v 61 := u4x3 h.g5.c1066 b37 b40 b59
  have b12 : ¬ v 12 := u4x1 h.g1.c245 (neg2 b6) (neg2 b45) (neg2 b48)
  exact u3x3 (d1871 v h) (neg2 b61) b12 b8

theorem d4399 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 59 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b8 : ¬ v 8 := u3x2 (d1803 v h) (neg2 b15) (neg2 b18)
  have b7 : ¬ v 7 := u3x0 (d1767 v h) (neg2 b16) (neg2 b18)
  have b47 : ¬ v 47 := u4x0 (d4398 v h) b8 b59 b88
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b89 : ¬ v 89 := u5x1 (d4397 v h) b47 (neg2 b18) b59 (neg2 b45)
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b87 : v 87 := u3x0 h.g7.c1395 b88 b89
  have b44 : ¬ v 44 := u4x2 h.g1.c344 (neg2 b16) (neg2 b18) (neg2 b46)
  have b5 : v 5 := u2x1 (d1885 v h) (neg2 b87)
  exact u7x7 (d4393 v h) b47 b44 (neg2 b5) b7 b8 b59 b43

theorem d4400 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 59 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr z))
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b18 : ¬ v 18 := u3x0 (d4399 v h) b59 b88
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b43 : ¬ v 43 := u3x1 (d1826 v h) (neg2 b45) (neg2 b6)
  have b47 : ¬ v 47 := u4x0 (d4398 v h) b8 b59 b88
  have b76 : v 76 := u4x2 (d2033 v h) b43 b60 b47
  have b49 : v 49 := u4x3 h.g6.c1149 b43 b47 b60
  have b62 : v 62 := u4x3 h.g6.c1147 b43 b47 b60
  have b46 : v 46 := u3x2 h.g8.c1435 (neg2 b91) (neg2 b76)
  have b14 : ¬ v 14 := u4x1 h.g1.c246 (neg2 b6) (neg2 b45) (neg2 b49)
  have b5 : v 5 := u3x0 (d1838 v h) (neg2 b62) b64
  have b12 : v 12 := u3x1 (d1872 v h) b14 b8
  have b7 : ¬ v 7 := u4x1 h.g0.c117 (neg2 b5) (neg2 b45) (neg2 b46)
  exact u4x4 (d4373 v h) (neg2 b12) b18 b7 (neg2 b5)

theorem d4401 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b33 : v 33 := u2x0 (d4390 v h) b88
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b32 : v 32 := u3x0 (d4396 v h) b59 b88
  have b18 : ¬ v 18 := u3x0 (d4399 v h) b59 b88
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b8 : v 8 := u3x0 (d4400 v h) b59 b88
  have b47 : v 47 := u5x1 (d4202 v h) (neg2 b6) (neg2 b91) (neg2 b45) (neg2 b8)
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b73 : v 73 := u3x0 (d4377 v h) b40 b64
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  have b65 : v 65 := u4x3 h.g6.c1096 b38 b40 (neg2 b73)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4402 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr z)
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b6 : v 6 := u1x0 (d4365 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  have b45 : v 45 := u3x1 (d4379 v h) (neg2 b33) b88
  have b59 : v 59 := u2x0 (d4401 v h) b88
  have b8 : v 8 := u3x0 (d3479 v h) (neg2 b59) b92
  have b18 : ¬ v 18 := u3x1 (d1803 v h) (neg2 b15) (neg2 b8)
  have b46 : ¬ v 46 := u4x3 h.g1.c243 (neg2 b6) (neg2 b8) (neg2 b45)
  have b47 : v 47 := u5x1 (d4202 v h) (neg2 b6) (neg2 b91) (neg2 b45) (neg2 b8)
  have b64 : ¬ v 64 := u3x1 h.g8.c1432 (neg2 b91) b18
  have b34 : ¬ v 34 := u3x1 (d4392 v h) b46 b88
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b73 : v 73 := u3x0 (d4377 v h) b40 b64
  have b39 : v 39 := u3x2 h.g8.c1434 (neg2 b91) (neg2 b73)
  have b36 : ¬ v 36 := u3x0 (d1821 v h) (neg2 b39) (neg2 b8)
  have b38 : ¬ v 38 := u4x2 h.g0.c222 (neg2 b6) (neg2 b8) (neg2 b39)
  have b62 : v 62 := u4x3 h.g5.c1039 b36 b40 b60
  have b65 : v 65 := u4x3 h.g6.c1096 b38 b40 (neg2 b73)
  have b11 : v 11 := u4x1 (d1740 v h) (neg2 b62) (neg2 b8) (neg2 b6)
  have b20 : v 20 := u4x2 h.g4.c821 b18 (neg2 b63) (neg2 b65)
  exact u3x3 (d1769 v h) (neg2 b20) (neg2 b11) (neg2 b16)

theorem d4403 (v : Nat → Prop) (h : Inputs v) : v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected z
  have b33 : v 33 := u2x0 (d4390 v h) b88
  exact u2x2 (d4402 v h) (neg2 b33) b88

theorem d4404 (v : Nat → Prop) (h : Inputs v) : v 64 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected z
  have b88 : v 88 := u1x0 (d4403 v h) 
  exact u2x2 h.g7.c1404 (neg2 b88) b64

theorem d4406 (v : Nat → Prop) (h : Inputs v) : v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected z
  have b64 : v 64 := u1x0 (d4404 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  exact u3x3 h.g8.c1432 (neg2 b91) (neg2 b64) b18

theorem d4408 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected z)
  have b18 : v 18 := u1x0 (d4406 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  exact u3x3 (d1803 v h) (neg2 b15) (neg2 b18) (neg2 b8)

theorem d4410 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected z)
  have b8 : ¬ v 8 := u1x0 (d4408 v h) 
  have b92 : ¬ v 92 := u1x0 (d3973 v h) 
  exact u3x3 (d3479 v h) b8 (neg2 b59) b92

theorem d4412 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr z)
  have b63 : v 63 := u1x0 (d4320 v h) 
  have b75 : ¬ v 75 := u1x0 (d4324 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b66 : ¬ v 66 := u1x0 (d4323 v h) 
  have b8 : ¬ v 8 := u1x0 (d4408 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b88 : v 88 := u1x0 (d4403 v h) 
  have b78 : ¬ v 78 := u1x0 (d4325 v h) 
  have b59 : ¬ v 59 := u1x0 (d4410 v h) 
  have b47 : v 47 := u3x2 (d4357 v h) b76 b59
  have b34 : ¬ v 34 := u5x0 (d4340 v h) b59 (neg2 b88) (neg2 b33) (neg2 b47)
  have b32 : v 32 := u4x0 (d3496 v h) b34 (neg2 b91) (neg2 b63)
  have b40 : ¬ v 40 := u4x0 (d4341 v h) (neg2 b32) (neg2 b33) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b47)
  have b37 : ¬ v 37 := u2x0 (d4375 v h) b40
  have b61 : v 61 := u4x3 h.g5.c1066 b37 b40 b59
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b48 : v 48 := u5x3 (d2163 v h) b46 (neg2 b91) b75 b66
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b43 : ¬ v 43 := u3x1 (d1829 v h) (neg2 b48) (neg2 b12)
  have b79 : ¬ v 79 := u3x0 (d4339 v h) (neg2 b73) (neg2 b88)
  have b80 : v 80 := u3x2 h.g8.c1448 b78 b79
  have b54 : v 54 := u3x0 (d4348 v h) b79 b59
  exact u7x7 (d4342 v h) (neg2 b54) (neg2 b80) b43 b46 (neg2 b32) b76 (neg2 b33)

theorem d4413 (v : Nat → Prop) (h : Inputs v) : v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected z
  have b15 : v 15 := u1x0 (d4321 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b18 : v 18 := u1x0 (d4406 v h) 
  have b88 : v 88 := u1x0 (d4403 v h) 
  have b8 : ¬ v 8 := u1x0 (d4408 v h) 
  have b59 : ¬ v 59 := u1x0 (d4410 v h) 
  have b72 : ¬ v 72 := u1x0 (d4327 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b47 : v 47 := u3x2 (d4357 v h) b76 b59
  have b33 : ¬ v 33 := u2x0 (d4412 v h) b76
  have b70 : v 70 := u6x1 (d1681 v h) b33 b59 (neg2 b16) (neg2 b15) b60
  have b32 : v 32 := u3x2 h.g8.c1433 (neg2 b91) (neg2 b70)
  have b31 : v 31 := u3x2 h.g7.c1408 (neg2 b88) (neg2 b70)
  have b30 : ¬ v 30 := u4x2 h.g1.c302 (neg2 b16) (neg2 b18) (neg2 b32)
  have b79 : ¬ v 79 := u5x0 (d2046 v h) (neg2 b91) (neg2 b32) (neg2 b88) (neg2 b31)
  have b35 : v 35 := u4x3 h.g5.c960 b30 b33 b59
  have b61 : v 61 := u4x3 h.g5.c958 b30 b33 b59
  have b54 : v 54 := u3x0 (d4348 v h) b79 b59
  have b12 : v 12 := u3x1 (d1871 v h) (neg2 b61) b8
  have b40 : ¬ v 40 := u6x0 (d4350 v h) (neg2 b54) (neg2 b12) b79 b76 (neg2 b47)
  have b37 : ¬ v 37 := u2x0 (d4375 v h) b40
  have b74 : ¬ v 74 := u4x3 h.g5.c1067 b37 b40 b59
  have b42 : v 42 := u4x3 h.g5.c1068 b37 b40 b59
  have b73 : v 73 := u3x1 h.g8.c1446 b72 b74
  have b39 : ¬ v 39 := u4x2 h.g2.c480 (neg2 b32) (neg2 b35) (neg2 b42)
  exact u3x3 h.g8.c1434 (neg2 b91) (neg2 b73) b39

theorem d4414 (v : Nat → Prop) (h : Inputs v) : v 46 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected z
  have b76 : v 76 := u1x0 (d4413 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  exact u3x3 h.g8.c1435 (neg2 b91) (neg2 b76) b46

theorem d4415 (v : Nat → Prop) (h : Inputs v) : v 45 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected z
  have b76 : v 76 := u1x0 (d4413 v h) 
  have b88 : v 88 := u1x0 (d4403 v h) 
  exact u3x3 h.g7.c1410 (neg2 b88) (neg2 b76) b45

theorem d4416 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected z)
  have b46 : v 46 := u1x0 (d4414 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b88 : v 88 := u1x0 (d4403 v h) 
  have b45 : v 45 := u1x0 (d4415 v h) 
  exact u5x5 (d2182 v h) (neg2 b79) (neg2 b45) (neg2 b88) (neg2 b91) (neg2 b46)

theorem d4417 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected z)
  have b46 : v 46 := u1x0 (d4414 v h) 
  have b45 : v 45 := u1x0 (d4415 v h) 
  have b88 : v 88 := u1x0 (d4403 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  exact u5x5 (d4108 v h) (neg2 b70) (neg2 b45) (neg2 b46) (neg2 b88) (neg2 b91)

theorem d4422 (v : Nat → Prop) (h : Inputs v) : v 54 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected z
  have b79 : ¬ v 79 := u1x0 (d4416 v h) 
  have b59 : ¬ v 59 := u1x0 (d4410 v h) 
  exact u3x3 (d4348 v h) b54 b79 b59

theorem d4424 (v : Nat → Prop) (h : Inputs v) : v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected z
  have b70 : ¬ v 70 := u1x0 (d4417 v h) 
  have b60 : ¬ v 60 := u1x0 (d3690 v h) 
  have b16 : v 16 := u1x0 (d4322 v h) 
  have b59 : ¬ v 59 := u1x0 (d4410 v h) 
  have b15 : v 15 := u1x0 (d4321 v h) 
  exact u6x6 (d1681 v h) b33 b70 b59 (neg2 b16) (neg2 b15) b60

theorem d4425 (v : Nat → Prop) (h : Inputs v) : v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected z
  have b33 : v 33 := u1x0 (d4424 v h) 
  have b59 : ¬ v 59 := u1x0 (d4410 v h) 
  have b88 : v 88 := u1x0 (d4403 v h) 
  have b76 : v 76 := u1x0 (d4413 v h) 
  have b45 : v 45 := u1x0 (d4415 v h) 
  exact u6x6 (d4356 v h) (neg2 b76) (neg2 b33) b59 (neg2 b88) b47 (neg2 b45)

theorem d4426 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected z)
  have b33 : v 33 := u1x0 (d4424 v h) 
  have b47 : v 47 := u1x0 (d4425 v h) 
  have b46 : v 46 := u1x0 (d4414 v h) 
  exact u4x4 h.g2.c499 (neg2 b32) (neg2 b33) (neg2 b46) (neg2 b47)

theorem d4433 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected z)
  have b47 : v 47 := u1x0 (d4425 v h) 
  have b33 : v 33 := u1x0 (d4424 v h) 
  have b54 : v 54 := u1x0 (d4422 v h) 
  exact u4x4 (d4338 v h) (neg2 b54) (neg2 b34) (neg2 b33) (neg2 b47)

theorem d4435 (v : Nat → Prop) (h : Inputs v) : False := by
  have b32 : ¬ v 32 := u1x0 (d4426 v h) 
  have b34 : ¬ v 34 := u1x0 (d4433 v h) 
  have b91 : v 91 := u1x0 (d4330 v h) 
  have b63 : v 63 := u1x0 (d4320 v h) 
  exact u4x4 (d3496 v h) b32 b34 (neg2 b91) (neg2 b63)

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d4435 v h
end Cached8101.ThreeBackup
