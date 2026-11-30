import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup47

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d22256 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 := by
  apply Classical.byContradiction
  intro rejected
  have b346 : v 346 := Classical.byContradiction (fun z => rejected z)
  have b33 : ¬ v 33 := u1x0 (d22253 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  exact u3x3 h.g52.c7134 (neg2 b346) (neg2 b189) b33

theorem d22260 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b33 : ¬ v 33 := u1x0 (d22253 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b26 : ¬ v 26 := u1x0 (d22153 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b34 : v 34 := u1x0 (d22248 v h) 
  have b76 : ¬ v 76 := u1x0 (d22252 v h) 
  have b75 : ¬ v 75 := u3x0 (d22246 v h) b3 b33
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b19 : ¬ v 19 := u3x0 (d21832 v h) (neg2 b34) (neg2 b2)
  have b235 : ¬ v 235 := u6x1 (d16975 v h) b19 b310 (neg2 b74) b311 b309
  have b41 : v 41 := u4x2 (d8014 v h) b17 b235 (neg2 b189)
  have b42 : v 42 := u7x1 (d19667 v h) b71 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b35 : ¬ v 35 := u8x1 (d22181 v h) b71 (neg2 b41) b72 b76 b75 (neg2 b34) b69
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  have b11 : ¬ v 11 := u4x1 h.g1.c95 (neg2 b2) (neg2 b34) (neg2 b38)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d22261 (v : Nat → Prop) (h : Inputs v) : v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected z
  have b33 : ¬ v 33 := u1x0 (d22253 v h) 
  have b266 : v 266 := u1x0 (d22232 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b275 : ¬ v 275 := u1x0 (d22228 v h) 
  have b337 : ¬ v 337 := u1x0 (d21928 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b339 : ¬ v 339 := u1x0 (d22236 v h) 
  have b311 : ¬ v 311 := u1x0 (d22233 v h) 
  have b76 : ¬ v 76 := u1x0 (d22252 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b163 : v 163 := u1x0 (d22238 v h) 
  have b34 : v 34 := u1x0 (d22248 v h) 
  have b374 : ¬ v 374 := u1x0 (d22255 v h) 
  have b346 : ¬ v 346 := u1x0 (d22256 v h) 
  have b81 : ¬ v 81 := u1x0 (d22254 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b75 : ¬ v 75 := u3x0 (d22246 v h) b3 b33
  have b338 : ¬ v 338 := u3x0 (d22072 v h) (neg2 b266) b261
  have b310 : ¬ v 310 := u3x0 (d22079 v h) (neg2 b266) b261
  have b2 : ¬ v 2 := u2x0 (d22260 v h) b3
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b41 : v 41 := u4x2 (d20497 v h) (neg2 b189) b2 b3
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b35 : ¬ v 35 := u8x1 (d22181 v h) b71 (neg2 b41) b72 b76 b75 (neg2 b34) b69
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b82 : ¬ v 82 := u5x2 h.g16.c1933 b35 b73 b75 b76
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b84 : ¬ v 84 := u5x2 (d17085 v h) (neg2 b244) b37 b374 b373
  have b83 : ¬ v 83 := u5x2 (d17036 v h) (neg2 b244) b37 b346 b345
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d22262 (v : Nat → Prop) (h : Inputs v) : v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected z
  have b3 : v 3 := u1x0 (d22261 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  have b33 : ¬ v 33 := u1x0 (d22253 v h) 
  exact u4x4 (d22121 v h) b6 (neg2 b3) (neg2 b189) b33

theorem d22263 (v : Nat → Prop) (h : Inputs v) : v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected z
  have b3 : v 3 := u1x0 (d22261 v h) 
  have b6 : v 6 := u1x0 (d22262 v h) 
  have b76 : ¬ v 76 := u1x0 (d22252 v h) 
  exact u4x4 (d22198 v h) b76 (neg2 b6) b75 (neg2 b3)

theorem d22264 (v : Nat → Prop) (h : Inputs v) : v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected z
  have b3 : v 3 := u1x0 (d22261 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b76 : ¬ v 76 := u1x0 (d22252 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u1x0 (d22262 v h) 
  exact u6x6 (d17857 v h) (neg2 b25) b74 (neg2 b6) b76 b17 (neg2 b3)

theorem d22270 (v : Nat → Prop) (h : Inputs v) : False := by
  have b74 : v 74 := u1x0 (d22264 v h) 
  have b75 : v 75 := u1x0 (d22263 v h) 
  have b33 : ¬ v 33 := u1x0 (d22253 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b189 : v 189 := u1x0 (d22227 v h) 
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d22270 v h
end Cached8101.EightSquare
