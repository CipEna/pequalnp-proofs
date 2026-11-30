import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup40

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d17841 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 2 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b70 : ¬ v 70 := u2x0 (d9095 v h) b18
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b21 : ¬ v 21 := u8x0 (d17762 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b444 : v 444 := u8x0 (d17812 v h) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b6 : v 6 := u6x0 (d17831 v h) b18 (neg2 b2) b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b243 : v 243 := u9x0 (d17838 v h) (neg2 b6) (neg2 b68) b59 (neg2 b378) b18 (neg2 b2) (neg2 b10) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b137 : ¬ v 137 := u5x2 (d13485 v h) (neg2 b444) b411 (neg2 b172) b60
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b100 : ¬ v 100 := u11x0 (d17829 v h) b283 b331 (neg2 b136) (neg2 b243) (neg2 b444) b21 b18 (neg2 b2) b69 (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b97 : ¬ v 97 := u3x1 h.g13.c1187 (neg2 b243) b53
  have b96 : ¬ v 96 := u3x1 h.g13.c1186 (neg2 b243) b45
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b34 : v 34 := u10x0 (d17840 v h) b12 (neg2 b86) b508 b60 b576 b548 b21 (neg2 b68) b18
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b26 : ¬ v 26 := u4x0 h.g5.c428 (neg2 b27) (neg2 b34) (neg2 b35)
  have b101 : v 101 := u7x0 (d17720 v h) b94 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  exact u9x9 (d17773 v h) (neg2 b101) (neg2 b86) b333 b285 b26 b283 b331 (neg2 b78) b18

theorem d17842 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 19 ∨ v 93 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 100 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b29 : ¬ v 29 := u9x4 (d17771 v h) b93 b100 b79 b6 (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b53 : ¬ v 53 := u8x0 (d17786 v h) (neg2 b5) (neg2 b12) b203 b79 b204 (neg2 b10) (neg2 b9)
  have b45 : ¬ v 45 := u8x0 (d17830 v h) (neg2 b12) (neg2 b5) b199 b198 b79 (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b61 : v 61 := u5x0 (d9936 v h) (neg2 b379) b21 b461 b462
  have b20 : v 20 := u12x0 (d13453 v h) b547 b508 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b17 : v 17 := u10x3 (d16482 v h) (neg2 b61) b19 b444 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  exact u8x8 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)

theorem d17843 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 217 ∨ v 27 ∨ v 8 ∨ v 19 ∨ ¬ v 5 ∨ v 212 ∨ ¬ v 136 ∨ v 289 ∨ v 337 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 444 ∨ v 443 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b35 : v 35 := u12x6 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b336 b288 b444 b19 b27
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  exact u6x6 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b213 b7

theorem d17844 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b79 : v 79 := u13x0 (d17842 v h) b19 b93 (neg2 b78) (neg2 b86) b100 b6 b444 (neg2 b68) b21 (neg2 b18) (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b29 : v 29 := u3x2 h.g27.c2430 (neg2 b476) (neg2 b63)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : v 101 := u16x0 (d17843 v h) b217 b27 b8 b19 (neg2 b5) b212 (neg2 b136) b289 b337 (neg2 b86) (neg2 b102) b444 b443 (neg2 b10) (neg2 b9)
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b7 : v 7 := u8x2 (d17765 v h) b94 b87 b8 (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u9x7 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) (neg2 b17)
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d17845 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 213 ∨ ¬ v 24 ∨ v 26 ∨ v 223 ∨ v 283 ∨ v 331 ∨ ¬ v 78 ∨ v 222 ∨ ¬ v 102 ∨ v 207 ∨ ¬ v 18 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b212 : v 212 := u8x7 (d14226 v h) (neg2 b2) b213 (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  exact u9x9 (d17728 v h) (neg2 b87) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)

theorem d17846 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 508 ∨ ¬ v 29 ∨ v 79 ∨ v 5 ∨ ¬ v 93 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 207 ∨ v 547 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b178 : ¬ v 178 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b183 : v 183 := u8x2 (d17825 v h) b100 b5 b178 b6 b79 (neg2 b10) (neg2 b9)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b101 : v 101 := u13x0 (d17845 v h) b213 (neg2 b24) b26 b223 b283 b331 (neg2 b78) b222 (neg2 b102) b207 (neg2 b18) (neg2 b2)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17847 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 218 ∨ v 26 ∨ ¬ v 93 ∨ v 325 ∨ v 277 ∨ v 283 ∨ v 331 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 207 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u9x0 (d17813 v h) b325 b277 (neg2 b93) (neg2 b86) (neg2 b3) (neg2 b102) (neg2 b20) (neg2 b58)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b87 : ¬ v 87 := u9x0 (d17728 v h) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d17848 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 29 ∨ v 79 ∨ v 5 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 207 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b178 : v 178 := u16x0 (d17846 v h) (neg2 b508) (neg2 b29) b79 b5 (neg2 b93) (neg2 b78) (neg2 b86) b243 b6 b207 b547 (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1950 (neg2 b78) b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1578 (neg2 b78) b14
  have b101 : v 101 := u15x0 (d17847 v h) b218 b26 (neg2 b93) b325 b277 b283 b331 (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17849 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 26 ∨ ¬ v 136 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 207 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b218 : v 218 := u15x1 (d17847 v h) b101 b26 (neg2 b93) b325 b277 b283 b331 (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18)
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b87 : ¬ v 87 := u9x0 (d17728 v h) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u6x6 (d5419 v h) (neg2 b62) b214 b212 (neg2 b136) b213 b7

theorem d17850 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 79 ∨ ¬ v 136 ∨ v 5 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b93 : v 93 := u11x0 (d17844 v h) (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b508 : ¬ v 508 := u16x0 (d17848 v h) (neg2 b29) b79 b5 (neg2 b93) (neg2 b3) (neg2 b78) (neg2 b86) b243 b6 b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b101 : v 101 := u14x0 (d17849 v h) b26 (neg2 b136) (neg2 b93) (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b17 : v 17 := u8x6 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 (neg2 b58)
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b19 : v 19 := u12x7 (d13453 v h) b20 b547 b508 b443 b575 b21 b444 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b347 : ¬ v 347 := u6x3 (d4225 v h) b21 (neg2 b86) b548 (neg2 b299) b547
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  exact u8x8 (d16666 v h) (neg2 b23) (neg2 b33) b534 (neg2 b42) (neg2 b17) b63 (neg2 b381) (neg2 b18)

theorem d17851 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 136 ∨ v 5 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b60 : ¬ v 60 := u2x1 h.g8.c753 (neg2 b136)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b26 : v 26 := u14x1 (d17849 v h) b101 (neg2 b136) (neg2 b93) (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u9x0 (d17813 v h) b325 b277 (neg2 b93) (neg2 b86) (neg2 b3) (neg2 b102) (neg2 b20) (neg2 b58)
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b35 : v 35 := u8x1 (d4989 v h) (neg2 b102) b40 b612 b508 b443 (neg2 b377) b444
  exact u8x8 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60

theorem d17852 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 101 ∨ ¬ v 79 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 86 ∨ v 547 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17853 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 5 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b93 : v 93 := u11x0 (d17844 v h) (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b29 : v 29 := u15x0 (d17851 v h) (neg2 b136) b5 (neg2 b93) (neg2 b3) (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b79 : v 79 := u14x1 (d17850 v h) (neg2 b29) (neg2 b136) b5 (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b101 : v 101 := u14x0 (d17849 v h) b26 (neg2 b136) (neg2 b93) (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b11 : ¬ v 11 := u10x0 (d17852 v h) (neg2 b101) (neg2 b79) (neg2 b29) (neg2 b93) (neg2 b86) b547 (neg2 b18) (neg2 b2) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17854 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 26 ∨ v 136 ∨ v 6 ∨ v 444 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d17855 (v : Nat → Prop) (h : Inputs v) : v 508 ∨ ¬ v 17 ∨ v 60 ∨ v 5 ∨ ¬ v 93 ∨ ¬ v 3 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 6 ∨ v 444 ∨ ¬ v 58 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : ¬ v 508 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b37 : ¬ v 37 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b33)
  have b20 : ¬ v 20 := u4x1 h.g4.c339 (neg2 b17) (neg2 b33) (neg2 b36)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b19 : v 19 := u12x7 (d13453 v h) b20 b547 b508 b443 b575 b21 b444 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b329 : v 329 := u8x0 (d14569 v h) (neg2 b382) (neg2 b377) b16 (neg2 b24) (neg2 b19) b6 b60
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  have b518 : ¬ v 518 := u2x0 h.g30.c2595 (neg2 b329)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b347 : ¬ v 347 := u6x3 (d4225 v h) b21 (neg2 b86) b548 (neg2 b299) b547
  have b23 : v 23 := u8x5 (d12128 v h) (neg2 b299) b576 b444 b575 b443 b21 (neg2 b93)
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  exact u8x8 (d16666 v h) (neg2 b23) (neg2 b33) b534 (neg2 b42) (neg2 b17) b63 (neg2 b381) (neg2 b18)

theorem d17856 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 5 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b136 : ¬ v 136 := u12x0 (d17853 v h) b5 (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b93 : v 93 := u11x0 (d17844 v h) (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b208 : ¬ v 208 := u6x0 (d17854 v h) b26 b136 b6 b444 (neg2 b68)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b17 : v 17 := u8x6 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 (neg2 b58)
  have b508 : v 508 := u14x0 (d17855 v h) (neg2 b17) b60 b5 (neg2 b93) (neg2 b3) (neg2 b86) (neg2 b102) b6 b444 (neg2 b58) b21 (neg2 b18) (neg2 b10)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b79 : v 79 := u16x2 (d17848 v h) (neg2 b508) (neg2 b29) b5 (neg2 b93) (neg2 b3) (neg2 b78) (neg2 b86) b243 b6 b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b11 : ¬ v 11 := u10x0 (d17852 v h) (neg2 b101) (neg2 b79) (neg2 b29) (neg2 b93) (neg2 b86) b547 (neg2 b18) (neg2 b2) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17857 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b136 : ¬ v 136 := u12x0 (d17853 v h) b5 (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b29 : ¬ v 29 := u12x0 (d17856 v h) b5 (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d17858 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 26 ∨ ¬ v 93 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b136 : ¬ v 136 := u14x2 (d17849 v h) b101 b26 (neg2 b93) (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  exact u6x6 (d17854 v h) (neg2 b208) b26 b136 b6 b444 (neg2 b68)

theorem d17859 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 93 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b101 : v 101 := u13x0 (d17858 v h) b26 (neg2 b93) (neg2 b78) (neg2 b86) (neg2 b102) b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  exact u8x8 (d17765 v h) b94 b87 b7 b8 (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)

theorem d17860 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b93 : v 93 := u11x0 (d17844 v h) (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : v 5 := u11x0 (d17857 v h) (neg2 b78) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b29 : ¬ v 29 := u13x0 (d17859 v h) (neg2 b5) (neg2 b93) (neg2 b78) (neg2 b86) (neg2 b102) b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b26 : v 26 := u13x1 (d17858 v h) b101 (neg2 b93) (neg2 b78) (neg2 b86) (neg2 b102) b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  exact u16x16 (d17843 v h) b101 b217 b27 b8 b19 (neg2 b5) b212 (neg2 b136) b289 b337 (neg2 b86) (neg2 b102) b444 b443 (neg2 b10) (neg2 b9)

theorem d17861 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 26 ∨ v 136 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  exact u5x5 (d10391 v h) (neg2 b74) b26 b137 b136 b138

theorem d17862 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 182 ∨ ¬ v 93 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 86 ∨ v 184 ∨ v 6 ∨ v 575 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17863 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 78 ∨ ¬ v 86 ∨ v 100 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b208 : ¬ v 208 := u6x0 (d17854 v h) b26 b136 b6 b444 (neg2 b68)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b173 : v 173 := u4x0 (d17861 v h) b26 b136 b6
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b13 : ¬ v 13 := u13x0 (d17862 v h) b182 (neg2 b93) (neg2 b101) (neg2 b29) (neg2 b86) b184 b6 b575 (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b20 : ¬ v 20 := u8x4 (d14226 v h) (neg2 b2) b213 (neg2 b24) (neg2 b18) (neg2 b57) b80 b212
  have b7 : v 7 := u10x1 (d13556 v h) b94 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b3 : v 3 := u6x3 (d15775 v h) b544 b12 (neg2 b85) (neg2 b58) b60
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b17 : ¬ v 17 := u9x8 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17864 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b78 : ¬ v 78 := u10x0 (d17860 v h) (neg2 b86) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b29 : ¬ v 29 := u11x0 (d17863 v h) b78 (neg2 b86) b100 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d17865 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 86 ∨ v 100 ∨ v 6 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b79 : v 79 := u9x2 (d17772 v h) b86 b100 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : v 183 := u6x3 (d9837 v h) (neg2 b78) (neg2 b72) b184 b182 b6
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b87 : ¬ v 87 := u9x1 (d17757 v h) b31 b361 b313 b316 b364 (neg2 b93) b576 b575
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b7 : v 7 := u8x2 (d17765 v h) b94 b87 b8 (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u10x5 (d13491 v h) b94 b8 (neg2 b73) (neg2 b72) b80 (neg2 b3) b217 (neg2 b17) b222
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d17866 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 85 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 182 ∨ v 184 ∨ v 6 ∨ v 575 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17867 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b86 : ¬ v 86 := u9x0 (d17864 v h) b243 b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b78 : ¬ v 78 := u11x0 (d17865 v h) (neg2 b101) (neg2 b29) b86 b100 b6 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b13 : ¬ v 13 := u13x0 (d17866 v h) (neg2 b85) (neg2 b101) (neg2 b29) (neg2 b93) b182 b184 b6 b575 (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : ¬ v 14 := u10x0 (d17811 v h) b79 b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d17868 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 100 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 94 ∨ v 603 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b367 : ¬ v 367 := u3x0 h.g22.c1996 (neg2 b78) b16
  have b319 : ¬ v 319 := u3x0 h.g18.c1624 (neg2 b78) b16
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b604 : ¬ v 604 := u2x0 h.g38.c3353 b66
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b606 : v 606 := u5x4 (d10255 v h) b317 (neg2 b100) b604 b603
  exact u2x2 h.g38.c3370 (neg2 b606) b365

theorem d17869 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 5 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 94 ∨ v 178 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b15 : ¬ v 15 := u11x0 (d17868 v h) (neg2 b100) (neg2 b78) (neg2 b86) (neg2 b29) (neg2 b94) b603 (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1927 (neg2 b100) b22
  have b310 : ¬ v 310 := u3x0 h.g17.c1555 (neg2 b100) b22
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b353 : ¬ v 353 := u6x4 (d10099 v h) b30 (neg2 b94) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17870 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 94 ∨ v 183 ∨ v 178 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b100 : ¬ v 100 := u12x0 (d17869 v h) b5 (neg2 b78) (neg2 b86) (neg2 b29) (neg2 b94) b178 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b182 : v 182 := u6x4 (d9837 v h) (neg2 b78) (neg2 b72) b184 b183 b6
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d17871 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b243 : v 243 := u8x0 (d17867 v h) b6 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b337 : ¬ v 337 := u3x0 h.g20.c1769 (neg2 b78) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1397 (neg2 b78) b6
  have b5 : v 5 := u13x0 (d17870 v h) (neg2 b78) (neg2 b86) (neg2 b29) (neg2 b94) b183 b178 b6 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b101 : ¬ v 101 := u11x1 (d13563 v h) b27 (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b79 : v 79 := u9x2 (d17771 v h) b93 b100 b6 (neg2 b29) (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b102 : ¬ v 102 := u16x11 (d17843 v h) b101 b217 b27 b8 b19 (neg2 b5) b212 (neg2 b136) b289 b337 (neg2 b86) b444 b443 (neg2 b10) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b258 : v 258 := u6x5 (d9889 v h) (neg2 b79) (neg2 b73) b259 b21 b257
  exact u2x2 h.g14.c1232 (neg2 b258) b23

theorem d17872 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 292 ∨ v 340 ∨ ¬ v 101 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d17874 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 94 ∨ v 87 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b7 : v 7 := u8x2 (d17765 v h) b94 b87 b8 (neg2 b78) (neg2 b58) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u9x7 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) (neg2 b17)
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d17875 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 87 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 222 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b8 : v 8 := u11x0 (d17874 v h) b94 b87 (neg2 b17) (neg2 b3) (neg2 b78) (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u10x10 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d17876 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : v 94 := u11x0 (d17875 v h) b87 (neg2 b17) (neg2 b3) (neg2 b78) b222 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b35 : v 35 := u12x6 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b336 b288 b444 b19 b27
  have b101 : ¬ v 101 := u11x1 (d13563 v h) b27 (neg2 b94) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d17877 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 93 ∨ v 27 ∨ v 26 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b218 : v 218 := u15x1 (d17847 v h) b101 b26 (neg2 b93) b325 b277 b283 b331 (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18)
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u6x6 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212 b214

theorem d17878 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b93 : v 93 := u11x0 (d17876 v h) (neg2 b29) (neg2 b78) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b101 : v 101 := u14x0 (d17877 v h) (neg2 b93) b27 b26 (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b444 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b17 : v 17 := u8x6 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 (neg2 b58)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d17879 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 14 ∨ ¬ v 11 ∨ v 198 ∨ v 193 ∨ v 203 ∨ v 214 ∨ ¬ v 94 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b30 : v 30 := u17x0 (d17796 v h) b328 b280 (neg2 b14) (neg2 b6) b79 b189 (neg2 b86) (neg2 b94) b508 b325 b277 (neg2 b3) b444 b21 (neg2 b58) b443
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  exact u9x9 (d5824 v h) (neg2 b87) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26

theorem d17880 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 86 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 68 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b19 : v 19 := u11x9 (d13584 v h) (neg2 b377) b576 b548 b508 b444 b443 b21 (neg2 b75) b507 (neg2 b86)
  exact u4x4 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d17881 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 79 ∨ v 219 ∨ v 214 ∨ ¬ v 94 ∨ v 508 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b14 : ¬ v 14 := u20x1 (d17879 v h) b79 (neg2 b11) b198 b193 b203 b214 (neg2 b94) b508 (neg2 b3) (neg2 b78) (neg2 b86) b243 (neg2 b6) b444 (neg2 b58) b21 (neg2 b2) (neg2 b10) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d17882 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 93 ∨ v 35 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d17883 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 334 ∨ v 286 ∨ v 7 ∨ ¬ v 93 ∨ ¬ v 94 ∨ v 101 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 207 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 4 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b218 : v 218 := u15x1 (d17847 v h) b101 b26 (neg2 b93) b325 b277 b283 b331 (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d17884 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 86 ∨ v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b29 : ¬ v 29 := u10x0 (d17878 v h) (neg2 b78) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b79 : ¬ v 79 := u8x0 (d17880 v h) b508 (neg2 b3) (neg2 b86) (neg2 b6) b444 (neg2 b68) b21
  have b93 : v 93 := u17x0 (d17881 v h) b79 b219 b214 (neg2 b94) b508 (neg2 b3) (neg2 b78) (neg2 b86) b243 (neg2 b6) b444 (neg2 b58) b21 (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b19 : v 19 := u9x0 (d17882 v h) (neg2 b93) b35 (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b26 : v 26 := u17x0 (d17883 v h) b334 b286 b7 (neg2 b93) (neg2 b94) b101 (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) b207 (neg2 b58) (neg2 b18) b4 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x3 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b26)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d17885 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 307 ∨ v 355 ∨ v 30 ∨ v 12 ∨ v 548 ∨ v 26 ∨ v 78 ∨ ¬ v 86 ∨ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b154 : v 154 := u6x2 (d9817 v h) b78 (neg2 b74) b153 b152 b26
  have b99 : v 99 := u2x1 h.g9.c819 (neg2 b154)
  have b358 : ¬ v 358 := u3x0 h.g21.c1926 (neg2 b99) b12
  have b310 : ¬ v 310 := u3x0 h.g17.c1554 (neg2 b99) b12
  have b353 : ¬ v 353 := u6x4 (d10099 v h) b30 (neg2 b94) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17886 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 27 ∨ ¬ v 29 ∨ v 78 ∨ ¬ v 86 ∨ v 100 ∨ v 5 ∨ v 207 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b94 : ¬ v 94 := u10x0 (d17885 v h) b307 b355 b30 b12 b548 b26 b78 (neg2 b86) b547
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b92 : ¬ v 92 := u10x0 (d14175 v h) b355 b307 b12 b310 b358 (neg2 b85) b543 b544 (neg2 b62)
  exact u2x2 h.g9.c816 (neg2 b153) b92

theorem d17887 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 223 ∨ v 27 ∨ ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  exact u12x12 (d6234 v h) (neg2 b94) (neg2 b102) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19 b27

theorem d17888 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 292 ∨ v 340 ∨ ¬ v 93 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ v 444 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d17889 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 29 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17890 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 29 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17891 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 212 ∨ v 94 ∨ ¬ v 19 ∨ v 222 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b20 : ¬ v 20 := u4x3 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19)
  exact u10x10 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d17892 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 29 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17893 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 94 ∨ v 12 ∨ v 3 ∨ ¬ v 19 ∨ v 27 ∨ v 26 ∨ v 136 ∨ v 222 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b8 : ¬ v 8 := u10x0 (d17891 v h) b212 b94 (neg2 b19) b222 (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  exact u3x3 h.g31.c2723 (neg2 b544) (neg2 b62) b8

theorem d17894 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 93 ∨ ¬ v 29 ∨ ¬ v 86 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d17895 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 8 ∨ v 12 ∨ v 3 ∨ ¬ v 19 ∨ ¬ v 101 ∨ v 27 ∨ v 26 ∨ v 136 ∨ v 222 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b173 : v 173 := u15x0 (d17893 v h) b94 b12 b3 (neg2 b19) b27 b26 b136 b222 (neg2 b6) (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b212 : v 212 := u10x1 (d17891 v h) (neg2 b8) b94 (neg2 b19) b222 (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  exact u11x11 (d6381 v h) (neg2 b87) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27

theorem d17896 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 31 ∨ v 23 ∨ v 608 ∨ ¬ v 101 ∨ v 27 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b610 : v 610 := u6x2 (d10266 v h) b31 (neg2 b311) b608 (neg2 b101) b607
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g38.c3414 (neg2 b610) (neg2 b335) b27

theorem d17897 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 86 ∨ v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b78 : ¬ v 78 := u9x0 (d17884 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b93 : v 93 := u13x0 (d17886 v h) b27 (neg2 b29) b78 (neg2 b86) b100 b5 b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u12x0 (d17887 v h) b223 b27 (neg2 b86) (neg2 b102) (neg2 b6) b444 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b3 : ¬ v 3 := u10x0 (d17889 v h) (neg2 b19) (neg2 b101) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u10x0 (d17890 v h) (neg2 b19) (neg2 b101) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b12 : ¬ v 12 := u10x0 (d17892 v h) (neg2 b19) (neg2 b101) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b16 : ¬ v 16 := u10x0 (d17894 v h) (neg2 b19) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b102) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b20 : ¬ v 20 := u4x3 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b94 : v 94 := u16x0 (d17895 v h) (neg2 b8) b12 b3 (neg2 b19) (neg2 b101) b27 b26 b136 b222 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b87 : ¬ v 87 := u11x0 (d6381 v h) (neg2 b101) b444 b339 b291 b289 b337 b443 b336 b288 b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b311 : ¬ v 311 := u8x0 (d17896 v h) b31 b23 b608 (neg2 b101) b27 b444 (neg2 b58)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d17898 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ v 93 ∨ v 217 ∨ v 219 ∨ v 214 ∨ ¬ v 94 ∨ v 508 ∨ ¬ v 86 ∨ v 243 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b79 : ¬ v 79 := u8x0 (d17880 v h) b508 (neg2 b3) (neg2 b86) (neg2 b6) b444 (neg2 b68) b21
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b87 : ¬ v 87 := u8x0 (d17730 v h) b327 b279 b280 b25 b328 b1 (neg2 b58)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  exact u6x6 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212 b214

theorem d17899 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 93 ∨ v 63 ∨ ¬ v 86 ∨ v 100 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : ¬ v 100 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b20 : v 20 := u12x0 (d13453 v h) b547 b508 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b17 : ¬ v 17 := u8x6 (d14870 v h) b63 b444 b21 (neg2 b36) (neg2 b18) (neg2 b20) (neg2 b376)
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b61 : ¬ v 61 := u10x0 (d16482 v h) b19 b444 b17 (neg2 b20) b373 (neg2 b68) (neg2 b378) (neg2 b75) (neg2 b18)
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b461 : ¬ v 461 := u2x0 h.g27.c2363 b45
  exact u5x5 (d9936 v h) b61 (neg2 b379) b21 b461 b462

theorem d17900 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 93 ∨ ¬ v 86 ∨ v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b29 : ¬ v 29 := u9x0 (d17897 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b19 : v 19 := u12x0 (d17899 v h) b93 b63 (neg2 b86) b100 (neg2 b6) b444 (neg2 b68) b21 (neg2 b18) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b78 : ¬ v 78 := u9x0 (d17884 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b3 : ¬ v 3 := u16x0 (d17898 v h) (neg2 b27) b93 b217 b219 b214 (neg2 b94) b508 (neg2 b86) b243 (neg2 b6) b444 (neg2 b68) b21 (neg2 b10) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b8 : v 8 := u3x2 h.g31.c2723 (neg2 b544) (neg2 b62)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b20 : ¬ v 20 := u4x3 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19)
  exact u10x10 (d13562 v h) b101 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d17901 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 86 ∨ v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b78 : ¬ v 78 := u9x0 (d17884 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : ¬ v 29 := u9x0 (d17897 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b19 : v 19 := u12x0 (d17899 v h) b93 b63 (neg2 b86) b100 (neg2 b6) b444 (neg2 b68) b21 (neg2 b18) (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u10x0 (d17900 v h) b93 (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b223 : v 223 := u12x1 (d17887 v h) b101 b27 (neg2 b86) (neg2 b102) (neg2 b6) b444 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d17902 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 27 ∨ ¬ v 93 ∨ v 217 ∨ v 219 ∨ v 508 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b35 : v 35 := u9x2 (d17882 v h) b19 (neg2 b93) (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27) (neg2 b31)

theorem d17903 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b78 : ¬ v 78 := u9x0 (d17884 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b29 : ¬ v 29 := u9x0 (d17897 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b93 : v 93 := u9x0 (d17901 v h) (neg2 b86) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b27 : v 27 := u12x2 (d17887 v h) b101 b223 (neg2 b86) (neg2 b102) (neg2 b6) b444 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b19 : v 19 := u14x0 (d17902 v h) (neg2 b27) (neg2 b93) b217 b219 b508 (neg2 b86) (neg2 b102) b289 b337 (neg2 b6) b444 (neg2 b58) b21
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d17904 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 87 ∨ ¬ v 17 ∨ v 94 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  exact u11x11 (d17875 v h) b94 b87 (neg2 b17) (neg2 b3) (neg2 b78) b222 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)

theorem d17905 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b86 : ¬ v 86 := u8x0 (d17903 v h) b243 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b87 : ¬ v 87 := u9x1 (d17757 v h) b31 b361 b313 b316 b364 (neg2 b93) b576 b575
  have b78 : ¬ v 78 := u9x0 (d17904 v h) b87 (neg2 b17) b94 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b85 : v 85 := u2x1 h.g9.c813 (neg2 b152)
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17906 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 101 ∨ v 212 ∨ v 222 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d17907 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 101 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b243 : v 243 := u7x0 (d17905 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b100 : ¬ v 100 := u12x0 (d17869 v h) b5 (neg2 b78) (neg2 b86) (neg2 b29) (neg2 b94) b178 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b14 : ¬ v 14 := u11x0 (d17906 v h) (neg2 b17) (neg2 b3) b101 b212 b222 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u10x10 (d13562 v h) b101 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d17908 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 100 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1973 (neg2 b100) b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1601 (neg2 b100) b23
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d17909 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b243 : v 243 := u7x0 (d17905 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b78 : ¬ v 78 := u8x0 (d17907 v h) b101 b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b100 : v 100 := u13x5 (d17886 v h) b93 b27 (neg2 b29) b78 (neg2 b86) b5 b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b19 : v 19 := u11x7 (d6446 v h) (neg2 b100) (neg2 b94) b336 b288 b289 b337 b443 (neg2 b86) b444 b27
  have b14 : ¬ v 14 := u10x0 (d17908 v h) (neg2 b19) (neg2 b100) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b20 : ¬ v 20 := u4x3 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19)
  exact u10x10 (d13562 v h) b101 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d17910 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : v 243 := u7x0 (d17905 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b101 : v 101 := u7x0 (d17909 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b100 : ¬ v 100 := u12x0 (d17869 v h) b5 (neg2 b78) (neg2 b86) (neg2 b29) (neg2 b94) b178 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  exact u3x3 h.g7.c617 (neg2 b68) (neg2 b79) b17

theorem d17911 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 19 ∨ ¬ v 101 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u8x8 (d17688 v h) (neg2 b101) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)

theorem d17912 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 102 ∨ v 361 ∨ v 313 ∨ v 580 ∨ ¬ v 85 ∨ v 14 ∨ ¬ v 94 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  exact u5x5 (d10207 v h) b311 b582 b579 (neg2 b94) b580

theorem d17913 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 584 ∨ v 361 ∨ v 313 ∨ ¬ v 85 ∨ v 14 ∨ ¬ v 101 ∨ ¬ v 95 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b586 : v 586 := u5x1 (d10215 v h) b311 (neg2 b95) b584 b583
  exact u2x2 h.g36.c3155 (neg2 b586) b359

theorem d17915 (v : Nat → Prop) (h : Inputs v) : v 582 ∨ v 580 ∨ v 24 ∨ v 32 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 94 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b582 : ¬ v 582 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b287 : ¬ v 287 := u6x1 (d10212 v h) b27 b582 b579 (neg2 b94) b580
  have b317 : ¬ v 317 := u6x1 (d10210 v h) b32 b582 b579 (neg2 b94) b580
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b610 : v 610 := u5x1 (d10263 v h) b317 b608 (neg2 b101) b607
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d17916 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 h.g26.c2285 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b6 : v 6 := u7x0 (d17871 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b243 : v 243 := u7x0 (d17905 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u3x1 h.g13.c1184 (neg2 b243) b21
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b101 : v 101 := u7x0 (d17909 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b78 : ¬ v 78 := u7x0 (d17910 v h) b444 (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b100 : v 100 := u13x5 (d17886 v h) b93 b27 (neg2 b29) b78 (neg2 b86) b5 b207 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b14 : ¬ v 14 := u10x0 (d17908 v h) (neg2 b19) (neg2 b100) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b20 : ¬ v 20 := u4x3 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b582 : v 582 := u9x0 (d17915 v h) b580 b24 b32 (neg2 b101) b27 (neg2 b94) b444 (neg2 b58)
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  exact u9x9 (d12741 v h) b61 b21 (neg2 b10) (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20

theorem d17917 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ v 101 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b100 : v 100 := u8x0 (d17825 v h) b5 b183 b178 b6 b79 (neg2 b10) (neg2 b9)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b243 : v 243 := u5x2 (d10006 v h) (neg2 b100) b21 b242 b241
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b94 : ¬ v 94 := u12x5 (d17869 v h) (neg2 b100) b5 (neg2 b78) (neg2 b86) (neg2 b29) b178 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b8 : v 8 := u7x2 (d17720 v h) b101 b94 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b207 : v 207 := u4x2 (d10312 v h) (neg2 b243) b208 b206
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  exact u8x8 (d17745 v h) b33 (neg2 b87) b328 b280 b25 (neg2 b95) b1 (neg2 b58)

theorem d17918 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 78 ∨ v 26 ∨ v 334 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 101 ∨ v 7 ∨ v 286 ∨ ¬ v 86 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 4 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b207 : v 207 := u17x11 (d17883 v h) b26 b334 b286 b7 (neg2 b93) (neg2 b94) b101 (neg2 b3) (neg2 b78) (neg2 b86) (neg2 b102) (neg2 b58) (neg2 b18) b4 (neg2 b10) (neg2 b9)
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  exact u2x2 h.g12.c1036 (neg2 b207) b87

theorem d17919 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 101 ∨ ¬ v 86 ∨ v 26 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 18 ∨ v 4 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b8 : ¬ v 8 := u9x0 (d17813 v h) b325 b277 (neg2 b93) (neg2 b86) (neg2 b3) (neg2 b102) (neg2 b20) (neg2 b58)
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  exact u16x16 (d17918 v h) (neg2 b94) (neg2 b78) b26 b334 (neg2 b93) (neg2 b102) b101 b7 b286 (neg2 b86) (neg2 b9) (neg2 b3) (neg2 b58) (neg2 b18) b4 (neg2 b10)

theorem d17920 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b93 : v 93 := u9x0 (d17917 v h) b101 (neg2 b86) (neg2 b29) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b78 : ¬ v 78 := u13x0 (d17919 v h) (neg2 b102) (neg2 b93) b101 (neg2 b86) b26 b7 (neg2 b20) (neg2 b68) (neg2 b18) b4 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d17921 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b101 : v 101 := u8x0 (d17920 v h) (neg2 b86) (neg2 b29) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b136 : v 136 := u4x2 (d17861 v h) b173 b26 b6
  have b100 : v 100 := u8x0 (d17825 v h) b5 b183 b178 b6 b79 (neg2 b10) (neg2 b9)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b243 : v 243 := u5x2 (d10006 v h) (neg2 b100) b21 b242 b241
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b94 : ¬ v 94 := u12x5 (d17869 v h) (neg2 b100) b5 (neg2 b78) (neg2 b86) (neg2 b29) b178 (neg2 b58) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b207 : v 207 := u4x2 (d10312 v h) (neg2 b243) b208 b206
  have b87 : ¬ v 87 := u9x0 (d17728 v h) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)
  exact u2x2 h.g12.c1036 (neg2 b207) b87

theorem d17922 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 93 ∨ ¬ v 101 ∨ ¬ v 86 ∨ ¬ v 29 ∨ v 17 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17923 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b101 : v 101 := u8x0 (d17920 v h) (neg2 b86) (neg2 b29) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b93 : v 93 := u8x0 (d17921 v h) (neg2 b86) (neg2 b29) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b3 : ¬ v 3 := u9x0 (d17922 v h) (neg2 b93) (neg2 b101) (neg2 b86) (neg2 b29) b17 (neg2 b58) (neg2 b10) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b173 : v 173 := u4x0 (d17861 v h) b26 b136 b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  exact u2x2 h.g9.c815 (neg2 b152) b30

theorem d17924 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b6 : ¬ v 6 := u4x0 h.g2.c211 (neg2 b10) (neg2 b27) (neg2 b29)
  have b86 : ¬ v 86 := u7x0 (d17923 v h) (neg2 b29) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b14 : ¬ v 14 := u10x0 (d17811 v h) b79 b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d17925 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 6 ∨ v 101 ∨ v 93 ∨ v 7 ∨ v 34 ∨ ¬ v 27 ∨ v 79 ∨ ¬ v 58 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b5 : v 5 := u8x1 (d17825 v h) b100 b183 b178 b6 b79 (neg2 b10) (neg2 b9)
  have b182 : v 182 := u6x4 (d9836 v h) b79 (neg2 b72) b184 b183 b6
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b12 : v 12 := u2x1 h.g10.c939 (neg2 b182)
  have b94 : v 94 := u7x1 (d17720 v h) b101 b8 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d17926 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 101 ∨ v 93 ∨ ¬ v 86 ∨ v 29 ∨ v 17 ∨ v 7 ∨ v 34 ∨ ¬ v 27 ∨ v 79 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b183 : ¬ v 183 := u2x0 h.g10.c940 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b243 : v 243 := u15x0 (d17925 v h) (neg2 b3) (neg2 b78) b6 b101 b93 b7 b34 (neg2 b27) b79 (neg2 b58) b21 (neg2 b2) (neg2 b10) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b94 : ¬ v 94 := u3x1 h.g13.c1185 (neg2 b243) b29
  have b8 : v 8 := u7x2 (d17720 v h) b101 b94 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u5x3 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b100 : v 100 := u8x0 (d17825 v h) b5 b183 b178 b6 b79 (neg2 b10) (neg2 b9)
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1701 (neg2 b100) b17
  have b280 : ¬ v 280 := u3x0 h.g15.c1329 (neg2 b100) b17
  have b275 : ¬ v 275 := u7x6 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d17927 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 86 ∨ v 508 ∨ v 34 ∨ v 548 ∨ v 547 ∨ v 507 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b434 : v 434 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b329 : v 329 := u2x1 h.g25.c2249 (neg2 b434)
  have b353 : ¬ v 353 := u2x1 h.g25.c2250 (neg2 b434)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d17928 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 5 ∨ v 214 ∨ v 178 ∨ v 29 ∨ v 7 ∨ ¬ v 58 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b243 : v 243 := u5x2 (d10006 v h) (neg2 b100) b21 b242 b241
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d17929 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 60 ∨ ¬ v 6 ∨ v 173 ∨ ¬ v 444 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b275 : v 275 := u10x2 (d16549 v h) (neg2 b207) b173 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b347 : ¬ v 347 := u6x0 (d17572 v h) (neg2 b275) (neg2 b68) b17 b21 (neg2 b444)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b42 : ¬ v 42 := u9x1 (d16460 v h) (neg2 b207) (neg2 b36) (neg2 b27) b522 b63 (neg2 b6) (neg2 b137) (neg2 b377)
  exact u2x2 h.g29.c2593 (neg2 b517) b42

theorem d17930 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 328 ∨ v 280 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 86 ∨ v 17 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u9x9 (d17683 v h) (neg2 b94) b25 (neg2 b86) b280 b328 b325 b277 b17 (neg2 b58)

theorem d17931 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 364 ∨ v 316 ∨ ¬ v 94 ∨ ¬ v 8 ∨ v 580 ∨ ¬ v 86 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u11x11 (d5087 v h) b23 b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)

theorem d17932 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 364 ∨ v 316 ∨ ¬ v 38 ∨ ¬ v 94 ∨ v 580 ∨ ¬ v 26 ∨ ¬ v 11 ∨ ¬ v 86 ∨ v 29 ∨ v 579 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b262 : ¬ v 262 := u2x0 h.g14.c1243 b30
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c110 (neg2 b11) (neg2 b13) (neg2 b38)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b81 : ¬ v 81 := u11x0 (d14771 v h) (neg2 b86) b580 (neg2 b94) b316 b364 b360 b312 b39 b23 b579
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  exact u4x4 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26) (neg2 b32)

theorem d17933 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 101 ∨ v 93 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b6 : v 6 := u15x0 (d17926 v h) b101 b93 (neg2 b86) b29 b17 b7 b34 (neg2 b27) b79 (neg2 b68) b21 (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b11 : v 11 := u8x0 (d17928 v h) b5 b214 b178 b29 b7 (neg2 b58) b21
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b207 : ¬ v 207 := u8x0 (d17929 v h) (neg2 b60) (neg2 b6) b173 (neg2 b444) (neg2 b68) b21 (neg2 b18)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10456 v h) (neg2 b60) b138
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b14 : ¬ v 14 := u11x0 (d17931 v h) b364 b316 (neg2 b94) (neg2 b8) b580 (neg2 b86) (neg2 b20) (neg2 b58) (neg2 b10) (neg2 b9)
  have b13 : ¬ v 13 := u14x0 (d17932 v h) b364 b316 (neg2 b38) (neg2 b94) b580 (neg2 b26) (neg2 b11) (neg2 b86) b29 b579 b21 (neg2 b18) (neg2 b2)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b39 : v 39 := u9x0 (d17912 v h) (neg2 b102) b361 b313 b580 (neg2 b85) b14 (neg2 b94) b579
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  exact u4x4 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36) (neg2 b39)

theorem d17934 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 93 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b6 : v 6 := u15x0 (d17926 v h) b101 b93 (neg2 b86) b29 b17 b7 b34 (neg2 b27) b79 (neg2 b68) b21 (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b11 : v 11 := u8x0 (d17928 v h) b5 b214 b178 b29 b7 (neg2 b58) b21
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b207 : ¬ v 207 := u8x0 (d17929 v h) (neg2 b60) (neg2 b6) b173 (neg2 b444) (neg2 b68) b21 (neg2 b18)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : v 243 := u9x0 (d17933 v h) b101 b93 (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  exact u3x3 h.g13.c1185 (neg2 b243) (neg2 b94) b29

theorem d17935 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 93 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b101 : v 101 := u8x0 (d17934 v h) b93 (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b243 : v 243 := u4x2 (d10462 v h) (neg2 b101) b29 b242
  have b94 : ¬ v 94 := u4x2 (d14810 v h) b29 (neg2 b101) b242
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u4x2 (d10312 v h) (neg2 b243) b208 b206
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b263 : v 263 := u6x5 (d9893 v h) b81 (neg2 b74) b264 b262 b29
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b31 : v 31 := u2x1 h.g14.c1246 (neg2 b263)
  have b24 : ¬ v 24 := u8x2 (d14226 v h) (neg2 b2) b213 (neg2 b18) (neg2 b20) (neg2 b57) b80 b212
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b26 : ¬ v 26 := u4x2 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b31)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  exact u9x9 (d17728 v h) (neg2 b87) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)

theorem d17936 (v : Nat → Prop) (h : Inputs v) : v 93 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : ¬ v 93 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b101 : v 101 := u8x0 (d17934 v h) b93 (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b243 : v 243 := u4x2 (d10462 v h) (neg2 b101) b29 b242
  have b94 : ¬ v 94 := u4x2 (d14810 v h) b29 (neg2 b101) b242
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b207 : v 207 := u4x2 (d10312 v h) (neg2 b243) b208 b206
  have b137 : v 137 := u8x0 (d17935 v h) b93 (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b60 : v 60 := u5x4 (d13485 v h) (neg2 b444) b411 (neg2 b137) (neg2 b172)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  exact u8x8 (d17929 v h) (neg2 b207) (neg2 b60) (neg2 b6) b173 (neg2 b444) (neg2 b68) b21 (neg2 b18)

theorem d17937 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 6 ∨ v 214 ∨ v 434 ∨ v 433 ∨ v 29 ∨ v 7 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b207 : v 207 := u4x1 (d16465 v h) b208 b29 (neg2 b75)
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b137 : ¬ v 137 := u3x2 (d9424 v h) b6 b173
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d17939 (v : Nat → Prop) (h : Inputs v) : v 137 ∨ v 8 ∨ v 5 ∨ ¬ v 26 ∨ v 138 ∨ v 263 ∨ v 219 ∨ v 214 ∨ v 258 ∨ v 434 ∨ v 433 ∨ v 257 ∨ v 29 ∨ v 7 ∨ v 34 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : ¬ v 137 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b136 : v 136 := u4x2 (d10387 v h) (neg2 b68) b137 b138
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b178 : v 178 := u8x3 (d17928 v h) b11 b5 b214 b29 b7 (neg2 b58) b21
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b262 : v 262 := u6x3 (d9893 v h) b81 (neg2 b74) b264 b29 b263
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b87 : ¬ v 87 := u2x1 h.g14.c1242 (neg2 b262)
  exact u2x2 h.g12.c1075 (neg2 b217) b87

theorem d17940 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 6 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b93 : v 93 := u7x0 (d17936 v h) (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b94 : v 94 := u10x0 (d17937 v h) b6 b214 b434 b433 b29 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b138 : ¬ v 138 := u3x0 (d12157 v h) (neg2 b78) (neg2 b444)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b26 : v 26 := u13x5 (d17919 v h) (neg2 b78) (neg2 b102) (neg2 b93) b101 (neg2 b86) b7 (neg2 b20) (neg2 b68) (neg2 b18) b4 (neg2 b10) (neg2 b9)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b8 : ¬ v 8 := u9x0 (d17813 v h) b325 b277 (neg2 b93) (neg2 b86) (neg2 b3) (neg2 b102) (neg2 b20) (neg2 b58)
  have b137 : v 137 := u20x0 (d17939 v h) b8 b5 (neg2 b26) b138 b263 b219 b214 b258 b434 b433 b257 b29 b7 b34 (neg2 b68) b21 (neg2 b18) (neg2 b10) (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b33 : v 33 := u9x7 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 (neg2 b93)
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b31 : v 31 := u9x0 (d17757 v h) (neg2 b87) b361 b313 b316 b364 (neg2 b93) b576 b575
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  exact u4x4 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26) (neg2 b31)

theorem d17941 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 136 ∨ ¬ v 94 ∨ v 6 ∨ v 214 ∨ v 184 ∨ v 7 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d17942 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr z)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  exact u3x3 h.g10.c907 (neg2 b173) (neg2 b92) b6

theorem d17943 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b93 : v 93 := u7x0 (d17936 v h) (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b94 : v 94 := u10x0 (d17937 v h) b6 b214 b434 b433 b29 b7 (neg2 b58) (neg2 b10) (neg2 b9)
  have b78 : ¬ v 78 := u8x0 (d17940 v h) b6 (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b26 : v 26 := u11x0 (d17941 v h) b136 (neg2 b94) b6 b214 b184 b7 b79 (neg2 b58) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b11 : v 11 := u8x0 (d17928 v h) b5 b214 b178 b29 b7 (neg2 b58) b21
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u5x2 (d10427 v h) (neg2 b61) b6 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b509 : v 509 := u5x2 (d10126 v h) b34 (neg2 b329) b508 b507
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u5x5 (d10275 v h) b37 (neg2 b299) b614 b612 (neg2 b102)

theorem d17944 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 6 ∨ v 214 ∨ v 434 ∨ v 433 ∨ v 29 ∨ v 7 ∨ ¬ v 444 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b207 : v 207 := u4x1 (d16465 v h) b208 b29 (neg2 b75)
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b60 : ¬ v 60 := u8x1 (d17929 v h) (neg2 b207) (neg2 b6) b173 (neg2 b444) (neg2 b68) b21 (neg2 b18)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d17945 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 94 ∨ ¬ v 6 ∨ v 327 ∨ v 243 ∨ ¬ v 86 ∨ v 17 ∨ ¬ v 61 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b104 : ¬ v 104 := u9x0 (d17834 v h) (neg2 b3) b243 b5 (neg2 b6) (neg2 b61) (neg2 b377) b59 (neg2 b10)
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b280 : v 280 := u11x2 (d17930 v h) (neg2 b3) b328 (neg2 b94) (neg2 b6) (neg2 b86) b17 (neg2 b27) (neg2 b58) (neg2 b10) (neg2 b9)
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b103 : v 103 := u2x1 h.g15.c1326 (neg2 b280)
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b43 : ¬ v 43 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b45)
  exact u2x2 h.g23.c2089 (neg2 b389) b43

theorem d17947 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 8 ∨ v 612 ∨ v 572 ∨ ¬ v 26 ∨ v 414 ∨ v 413 ∨ ¬ v 92 ∨ v 3 ∨ ¬ v 94 ∨ ¬ v 102 ∨ v 29 ∨ v 508 ∨ ¬ v 20 ∨ ¬ v 382 ∨ v 579 ∨ ¬ v 18 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b317 : ¬ v 317 := u11x5 (d12418 v h) (neg2 b24) b572 (neg2 b8) b3 b413 b414 (neg2 b92) (neg2 b2) (neg2 b20) (neg2 b18)
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b509 : v 509 := u5x4 (d12561 v h) b40 (neg2 b382) b508 (neg2 b365)
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94) b580

theorem d17948 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 3 ∨ ¬ v 94 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ v 258 ∨ ¬ v 86 ∨ v 29 ∨ ¬ v 444 ∨ ¬ v 382 ∨ v 579 ∨ v 507 ∨ v 411 ∨ v 21 ∨ ¬ v 18 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b60 : v 60 := u4x3 (d13658 v h) (neg2 b444) (neg2 b138) b411
  have b413 : ¬ v 413 := u3x1 (d10450 v h) (neg2 b444) (neg2 b138)
  have b414 : ¬ v 414 := u3x1 (d10453 v h) (neg2 b444) (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b24 : ¬ v 24 := u18x0 (d17947 v h) (neg2 b8) b612 b572 (neg2 b26) b414 b413 (neg2 b92) b3 (neg2 b94) (neg2 b102) b29 b508 (neg2 b20) (neg2 b382) b579 (neg2 b18) (neg2 b2)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d17949 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 137 ∨ v 219 ∨ v 214 ∨ ¬ v 102 ∨ ¬ v 93 ∨ v 434 ∨ v 433 ∨ ¬ v 86 ∨ v 7 ∨ v 548 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b38 : ¬ v 38 := u4x3 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d17950 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 8 ∨ v 612 ∨ ¬ v 26 ∨ ¬ v 85 ∨ ¬ v 94 ∨ ¬ v 102 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d17951 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 26 ∨ ¬ v 137 ∨ ¬ v 94 ∨ ¬ v 102 ∨ v 303 ∨ v 351 ∨ v 258 ∨ ¬ v 86 ∨ ¬ v 444 ∨ ¬ v 58 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b60 : v 60 := u5x4 (d13485 v h) (neg2 b444) b411 (neg2 b137) (neg2 b172)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b24 : ¬ v 24 := u11x0 (d17950 v h) (neg2 b8) b612 (neg2 b26) (neg2 b85) (neg2 b94) (neg2 b102) (neg2 b20) (neg2 b58) (neg2 b18) (neg2 b2)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d17952 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 208 ∨ ¬ v 85 ∨ v 78 ∨ v 5 ∨ ¬ v 93 ∨ ¬ v 86 ∨ v 29 ∨ v 508 ∨ v 7 ∨ v 34 ∨ v 576 ∨ v 548 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 21 ∨ v 4 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b11 : v 11 := u8x0 (d17928 v h) b5 b214 b178 b29 b7 (neg2 b58) b21
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b578 : v 578 := u6x3 (d10206 v h) b21 (neg2 b299) b576 b575 (neg2 b93)
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u3x1 h.g35.c3079 (neg2 b578) b22
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d17953 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 68 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b93 : v 93 := u7x0 (d17936 v h) (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b6 : v 6 := u7x0 (d17943 v h) (neg2 b86) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b94 : v 94 := u13x0 (d17944 v h) (neg2 b6) b214 b434 b433 b29 b7 (neg2 b444) (neg2 b68) b21 (neg2 b18) (neg2 b10) (neg2 b9)
  have b3 : ¬ v 3 := u12x0 (d17945 v h) (neg2 b94) (neg2 b6) b327 b243 (neg2 b86) b17 (neg2 b61) b59 (neg2 b58) (neg2 b10) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u19x0 (d17948 v h) b3 (neg2 b94) (neg2 b102) b303 b351 b258 (neg2 b86) b29 (neg2 b444) (neg2 b382) b579 b507 b411 b21 (neg2 b18) b4 (neg2 b2) (neg2 b10)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b26 : v 26 := u15x0 (d17949 v h) (neg2 b137) b219 b214 (neg2 b102) (neg2 b93) b434 b433 (neg2 b86) b7 b548 (neg2 b20) (neg2 b58) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u15x0 (d17951 v h) (neg2 b26) (neg2 b137) (neg2 b94) (neg2 b102) b303 b351 b258 (neg2 b86) (neg2 b444) (neg2 b58) b21 (neg2 b18) (neg2 b2) (neg2 b10)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : v 8 := u19x0 (d17952 v h) (neg2 b208) (neg2 b85) b78 b5 (neg2 b93) (neg2 b86) b29 b508 b7 b34 b576 b548 (neg2 b20) (neg2 b58) b21 b4 (neg2 b10) (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b24 : ¬ v 24 := u11x0 (d17950 v h) (neg2 b8) b612 (neg2 b26) (neg2 b85) (neg2 b94) (neg2 b102) (neg2 b20) (neg2 b58) (neg2 b18) (neg2 b2)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d17954 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 214 ∨ v 184 ∨ v 179 ∨ v 334 ∨ v 286 ∨ ¬ v 94 ∨ v 182 ∨ v 177 ∨ v 7 ∨ ¬ v 27 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 2 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b78 : ¬ v 78 := u9x6 (d5824 v h) (neg2 b87) (neg2 b94) b286 b334 b330 b282 b4 b26
  have b136 : v 136 := u11x1 (d17941 v h) b26 (neg2 b94) b6 b214 b184 b7 b79 (neg2 b58) (neg2 b10) (neg2 b9)
  exact u2x2 h.g8.c752 (neg2 b136) b78

theorem d17955 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 218 ∨ ¬ v 6 ∨ v 123 ∨ v 219 ∨ v 327 ∨ v 279 ∨ v 243 ∨ v 192 ∨ v 172 ∨ v 508 ∨ v 7 ∨ ¬ v 444 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b378 : v 378 := u2x0 h.g27.c2402 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2048 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b104 : ¬ v 104 := u9x0 (d17834 v h) (neg2 b3) b243 b5 (neg2 b6) (neg2 b61) (neg2 b377) b59 (neg2 b10)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b217 : ¬ v 217 := u11x0 (d17836 v h) b279 b327 b328 b25 b1 b243 (neg2 b58) b59 (neg2 b10) (neg2 b9)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b614 : v 614 := u9x0 (d12207 v h) b373 (neg2 b378) b7 b37 b33 b612 b508 (neg2 b102)
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b347 : ¬ v 347 := u3x1 h.g39.c3457 (neg2 b614) b37
  have b509 : ¬ v 509 := u12x4 (d12435 v h) b33 (neg2 b39) b59 (neg2 b444) (neg2 b614) b123 b373 (neg2 b36) (neg2 b20) b124 (neg2 b75)
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d17956 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 3 ∨ v 218 ∨ ¬ v 6 ∨ v 219 ∨ ¬ v 94 ∨ ¬ v 102 ∨ ¬ v 444 ∨ ¬ v 68 ∨ v 21 ∨ ¬ v 18 ∨ v 69 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b138 : ¬ v 138 := u3x0 h.g9.c770 (neg2 b94) b26
  have b137 : v 137 := u5x2 (d10391 v h) (neg2 b74) b26 b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b275 : ¬ v 275 := u6x1 (d17572 v h) (neg2 b347) (neg2 b68) b17 b21 (neg2 b444)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  have b385 : v 385 := u10x5 (d16050 v h) b323 (neg2 b444) b578 b550 b17 (neg2 b68) (neg2 b376) (neg2 b18) b69
  exact u2x2 h.g23.c2076 (neg2 b385) b275

theorem d17957 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 136 ∨ v 218 ∨ v 219 ∨ ¬ v 208 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b85 : ¬ v 85 := u2x1 h.g12.c1076 (neg2 b217)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  exact u4x4 (d10387 v h) (neg2 b68) b137 b136 b138

theorem d17958 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 87 ∨ v 352 ∨ v 304 ∨ v 37 ∨ v 303 ∨ v 351 ∨ v 29 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b299 : ¬ v 299 := u7x2 (d10038 v h) (neg2 b87) b29 b301 b300 b303 b304
  have b347 : ¬ v 347 := u7x3 (d10096 v h) (neg2 b87) b29 b352 b349 b351 b348
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d17960 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 92 ∨ v 37 ∨ ¬ v 8 ∨ ¬ v 26 ∨ v 580 ∨ v 572 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 93 ∨ ¬ v 444 ∨ v 571 ∨ v 575 ∨ v 21 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b317 : ¬ v 317 := u18x11 (d12413 v h) b21 (neg2 b444) (neg2 b347) (neg2 b26) (neg2 b27) (neg2 b94) b580 b576 b572 (neg2 b8) b571 (neg2 b6) (neg2 b92) b575 (neg2 b20) (neg2 b93) (neg2 b18)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d17961 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 37 ∨ ¬ v 8 ∨ ¬ v 26 ∨ v 580 ∨ v 572 ∨ ¬ v 6 ∨ ¬ v 94 ∨ ¬ v 93 ∨ ¬ v 444 ∨ v 571 ∨ ¬ v 376 ∨ v 411 ∨ v 575 ∨ ¬ v 377 ∨ v 21 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b60 : v 60 := u4x3 (d13658 v h) (neg2 b444) (neg2 b138) b411
  have b347 : ¬ v 347 := u15x0 (d17960 v h) (neg2 b92) b37 (neg2 b8) (neg2 b26) b580 b572 (neg2 b6) (neg2 b94) (neg2 b93) (neg2 b444) b571 b575 b21 (neg2 b18)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d17962 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 24 ∨ v 612 ∨ v 37 ∨ ¬ v 102 ∨ ¬ v 444 ∨ ¬ v 58 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b317 : ¬ v 317 := u6x0 (d17538 v h) b24 b578 b550 (neg2 b58) (neg2 b444)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d17963 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 2 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b18 : v 18 := u5x0 (d17841 v h) (neg2 b2) b69 (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b59 : ¬ v 59 := u2x1 h.g7.c615 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b444 : v 444 := u6x0 (d17916 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b29 : ¬ v 29 := u6x0 (d17924 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b86 : ¬ v 86 := u6x0 (d17953 v h) (neg2 b68) (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b6 : v 6 := u16x0 (d17954 v h) b214 b184 b179 b334 b286 (neg2 b94) b182 b177 b7 (neg2 b27) b79 (neg2 b58) (neg2 b2) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b3 : ¬ v 3 := u17x0 (d17955 v h) b218 (neg2 b6) b123 b219 b327 b279 b243 b192 b172 b508 b7 (neg2 b444) b59 (neg2 b58) (neg2 b10) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b26 : v 26 := u13x0 (d17956 v h) b3 b218 (neg2 b6) b219 (neg2 b94) (neg2 b102) (neg2 b444) (neg2 b68) b21 (neg2 b18) b69 (neg2 b10)
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b138 : ¬ v 138 := u17x0 (d17961 v h) b37 (neg2 b8) (neg2 b26) b580 b572 (neg2 b6) (neg2 b94) (neg2 b93) (neg2 b444) b571 (neg2 b376) b411 b575 (neg2 b377) b21 (neg2 b18)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b24 : ¬ v 24 := u11x0 (d17950 v h) (neg2 b8) b612 (neg2 b26) (neg2 b85) (neg2 b94) (neg2 b102) (neg2 b20) (neg2 b58) (neg2 b18) (neg2 b2)
  have b347 : ¬ v 347 := u8x0 (d17962 v h) b24 b612 b37 (neg2 b102) (neg2 b444) (neg2 b58) b21
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b60 : v 60 := u9x8 (d13822 v h) b508 b612 b347 b37 b34 (neg2 b102) b411 b507
  have b517 : v 517 := u5x3 (d9977 v h) (neg2 b60) (neg2 b376) b34 b518
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b42 : v 42 := u2x1 h.g29.c2593 (neg2 b517)
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  exact u4x4 h.g5.c456 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d17964 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b5 : v 5 := u3x2 h.g10.c906 (neg2 b173) (neg2 b91)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d17965 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 94 ∨ v 208 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 207 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b212 : v 212 := u9x3 (d17718 v h) (neg2 b20) b218 b213 b217 (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  exact u10x10 (d14170 v h) (neg2 b78) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)

theorem d17966 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 20 ∨ v 218 ∨ v 208 ∨ ¬ v 21 ∨ v 143 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b24 : ¬ v 24 := u4x3 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b21)
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u2x2 h.g12.c1091 (neg2 b222) b22

theorem d17967 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 60 ∨ v 444 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 137 ∨ v 18 ∨ v 411 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : v 544 := u8x3 (d14573 v h) b4 b411 b18 b444 (neg2 b85) b6 b60
  exact u2x2 h.g31.c2718 (neg2 b544) b64

theorem d17970 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 87 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 86 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b79 : v 79 := u10x1 (d17811 v h) (neg2 b14) b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  exact u9x9 (d17757 v h) b31 (neg2 b87) b361 b313 b316 b364 (neg2 b93) b576 b575

theorem d17971 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 552 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 6 ∨ v 182 ∨ v 86 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b14 : ¬ v 14 := u10x0 (d17970 v h) (neg2 b87) b20 (neg2 b101) (neg2 b21) (neg2 b29) b86 (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b554 : ¬ v 554 := u2x0 h.g32.c2817 b353
  exact u5x5 (d10151 v h) b305 b554 b552 b551 (neg2 b87)

theorem d17972 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 208 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b20 : ¬ v 20 := u12x0 (d17965 v h) b94 b208 (neg2 b21) (neg2 b29) b207 (neg2 b93) (neg2 b85) b18 (neg2 b58) (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b8 : v 8 := u10x0 (d17966 v h) b20 b218 b208 (neg2 b21) b143 b18 b69 (neg2 b10) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b552 : ¬ v 552 := u3x0 h.g32.c2805 (neg2 b62) b28
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b212 : ¬ v 212 := u12x0 (d17971 v h) b552 b20 (neg2 b101) (neg2 b21) (neg2 b29) b6 b182 b86 (neg2 b58) (neg2 b10) (neg2 b9)
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b14 : ¬ v 14 := u10x0 (d17970 v h) (neg2 b87) b20 (neg2 b101) (neg2 b21) (neg2 b29) b86 (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d17973 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 444 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b94 : v 94 := u9x0 (d17972 v h) b208 (neg2 b21) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b576 : v 576 := u10x7 (d13085 v h) b19 b443 b575 b411 b8 (neg2 b62) (neg2 b93) b444 b18
  have b14 : ¬ v 14 := u12x4 (d17657 v h) (neg2 b29) (neg2 b27) (neg2 b93) b8 b444 (neg2 b21) b411 b575 b443 b18 (neg2 b10)
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b60 : ¬ v 60 := u3x1 h.g35.c3059 (neg2 b576) b18
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b212 : ¬ v 212 := u10x0 (d17967 v h) b60 b444 (neg2 b29) b6 (neg2 b137) b18 b411 (neg2 b10) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b213 : v 213 := u9x2 (d17718 v h) (neg2 b20) b218 b212 b217 (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  exact u2x2 h.g12.c1066 (neg2 b213) b13

theorem d17974 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b94 : v 94 := u9x0 (d17972 v h) b208 (neg2 b21) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b20 : ¬ v 20 := u9x0 (d17973 v h) b444 (neg2 b21) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b8 : v 8 := u10x4 (d13085 v h) b19 b443 b575 b411 (neg2 b62) (neg2 b93) b576 b444 b18
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b23 : ¬ v 23 := u4x3 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b21)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d17975 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 207 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  exact u12x12 (d17965 v h) (neg2 b20) b94 b208 (neg2 b21) (neg2 b29) b207 (neg2 b93) (neg2 b85) b18 (neg2 b58) (neg2 b10) (neg2 b9)

theorem d17976 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 8 ∨ v 544 ∨ ¬ v 21 ∨ ¬ v 29 ∨ v 143 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  exact u10x10 (d14170 v h) (neg2 b78) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)

theorem d17977 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 208 ∨ v 5 ∨ v 544 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b358 : ¬ v 358 := u3x0 h.g21.c1927 (neg2 b100) b22
  have b310 : ¬ v 310 := u3x0 h.g17.c1555 (neg2 b100) b22
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  exact u10x10 (d14170 v h) (neg2 b78) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)

theorem d17979 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 544 ∨ ¬ v 21 ∨ v 143 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b147 : ¬ v 147 := u2x0 h.g9.c801 b22
  have b358 : ¬ v 358 := u3x0 h.g21.c1927 (neg2 b100) b22
  have b310 : ¬ v 310 := u3x0 h.g17.c1555 (neg2 b100) b22
  have b78 : v 78 := u6x0 (d9812 v h) (neg2 b73) b149 b147 b148 b18
  exact u10x10 (d14170 v h) (neg2 b78) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)

theorem d17981 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 149 ∨ v 544 ∨ v 60 ∨ ¬ v 21 ∨ v 148 ∨ ¬ v 85 ∨ v 18 ∨ ¬ v 68 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b147 : v 147 := u6x3 (d9812 v h) b78 (neg2 b73) b149 b148 b18
  have b22 : ¬ v 22 := u4x3 h.g2.c191 (neg2 b10) (neg2 b12) (neg2 b21)
  exact u2x2 h.g9.c801 (neg2 b147) b22

theorem d17982 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b444 : v 444 := u8x0 (d17974 v h) (neg2 b21) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b19 : ¬ v 19 := u4x0 h.g3.c323 (neg2 b21) (neg2 b27) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b208 : v 208 := u10x0 (d17976 v h) b8 b544 (neg2 b21) (neg2 b29) b143 b18 b69 (neg2 b10) (neg2 b9)
  have b101 : v 101 := u10x0 (d17977 v h) (neg2 b208) b5 b544 (neg2 b20) (neg2 b21) b18 b69 (neg2 b10) (neg2 b9)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b184 : ¬ v 184 := u8x0 (d17979 v h) b544 (neg2 b21) b143 b18 b69 (neg2 b10) (neg2 b9)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b179 : v 179 := u10x2 (d17811 v h) (neg2 b14) b79 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b149 : ¬ v 149 := u2x0 h.g9.c806 (neg2 b100)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b3 : v 3 := u10x0 (d17981 v h) b149 b544 b60 (neg2 b21) b148 (neg2 b85) b18 (neg2 b68) (neg2 b10)
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b578 : ¬ v 578 := u3x0 h.g35.c3074 (neg2 b323) b17
  have b606 : ¬ v 606 := u3x0 h.g38.c3371 (neg2 b323) b17
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  exact u6x6 (d10256 v h) b23 (neg2 b311) (neg2 b100) b604 b603 b606

theorem d17983 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 11 ∨ v 8 ∨ v 444 ∨ v 189 ∨ v 179 ∨ ¬ v 29 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b149 : ¬ v 149 := u2x0 h.g9.c805 b99
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b79 : v 79 := u10x1 (d17811 v h) (neg2 b14) b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b147 : v 147 := u6x3 (d9813 v h) (neg2 b79) (neg2 b73) b149 b148 b18
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b19 : v 19 := u10x0 (d13085 v h) b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b22 : v 22 := u2x1 h.g9.c801 (neg2 b147)
  exact u4x4 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19) (neg2 b22)

theorem d17984 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 444 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b21 : ¬ v 21 := u7x0 (d17982 v h) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b14 : ¬ v 14 := u11x0 (d17983 v h) (neg2 b11) b8 b444 b189 b179 (neg2 b29) b18 b69 (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b78 : ¬ v 78 := u6x0 (d9837 v h) (neg2 b72) b184 b183 b182 b6
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b329 : ¬ v 329 := u9x0 (d8351 v h) b544 b6 b444 b443 b4 b543 (neg2 b85) b18
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b445 : ¬ v 445 := u3x0 h.g26.c2310 (neg2 b281) b18
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  exact u3x3 h.g31.c2738 (neg2 b546) (neg2 b335) b6

theorem d17985 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 101 ∨ v 21 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 93 ∨ v 187 ∨ v 177 ∨ ¬ v 85 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b79 : v 79 := u10x1 (d17811 v h) (neg2 b14) b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b87 : ¬ v 87 := u9x1 (d17757 v h) b31 b361 b313 b316 b364 (neg2 b93) b576 b575
  have b88 : ¬ v 88 := u11x0 (d6337 v h) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b19 : v 19 := u9x3 (d10522 v h) b6 b288 (neg2 b93) (neg2 b79) b336 b340 b292 (neg2 b85)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b24)

theorem d17986 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 364 ∨ v 316 ∨ v 31 ∨ ¬ v 87 ∨ ¬ v 79 ∨ ¬ v 93 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  exact u9x9 (d17757 v h) b31 (neg2 b87) b361 b313 b316 b364 (neg2 b93) b576 b575

theorem d17987 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 544 ∨ v 310 ∨ v 358 ∨ ¬ v 79 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 543 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d17988 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 11 ∨ ¬ v 87 ∨ ¬ v 79 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 575 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  exact u8x8 (d17986 v h) b23 b364 b316 b31 (neg2 b87) (neg2 b79) (neg2 b93) b575

theorem d17989 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 79 ∨ v 444 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b21 : ¬ v 21 := u7x0 (d17982 v h) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b60 : v 60 := u10x1 (d17967 v h) (neg2 b212) b444 (neg2 b29) b6 (neg2 b137) b18 b411 (neg2 b10) (neg2 b9)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b13 : ¬ v 13 := u10x0 (d17988 v h) (neg2 b22) (neg2 b11) (neg2 b87) (neg2 b79) (neg2 b101) (neg2 b29) (neg2 b93) b575 (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d17991 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 364 ∨ v 316 ∨ ¬ v 79 ∨ v 14 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d17992 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 16 ∨ ¬ v 79 ∨ v 608 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d17993 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 15 ∨ ¬ v 79 ∨ v 14 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 575 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  exact u8x8 (d17991 v h) b23 b364 b316 (neg2 b79) b14 (neg2 b93) (neg2 b85) b575

theorem d17994 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 14 ∨ v 444 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b21 : ¬ v 21 := u7x0 (d17982 v h) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b8 : v 8 := u8x0 (d17984 v h) b444 (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b24 : v 24 := u8x0 (d17992 v h) b16 (neg2 b79) b608 (neg2 b101) (neg2 b93) (neg2 b85) b607
  have b13 : ¬ v 13 := u11x0 (d17993 v h) (neg2 b24) (neg2 b15) (neg2 b79) b14 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b575 (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d17995 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 444 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b8 : v 8 := u8x0 (d17984 v h) b444 (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b21 : ¬ v 21 := u7x0 (d17982 v h) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b212 : ¬ v 212 := u9x0 (d17989 v h) (neg2 b79) b444 (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b15 : ¬ v 15 := u9x0 (d17994 v h) b14 b444 (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b144 : ¬ v 144 := u2x0 h.g9.c793 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b23 : v 23 := u8x0 (d17991 v h) b364 b316 (neg2 b79) b14 (neg2 b93) (neg2 b85) b575
  exact u4x4 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22) (neg2 b23)

theorem d17996 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b21 : ¬ v 21 := u7x0 (d17982 v h) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b8 : v 8 := u8x0 (d17984 v h) b444 (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b14 : v 14 := u8x0 (d17995 v h) b444 (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b79 : v 79 := u10x1 (d17811 v h) (neg2 b14) b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : ¬ v 212 := u9x0 (d17989 v h) (neg2 b79) b444 (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b19 : v 19 := u9x3 (d10522 v h) b6 b288 (neg2 b93) (neg2 b79) b336 b340 b292 (neg2 b85)
  have b24 : v 24 := u8x0 (d17992 v h) b16 (neg2 b79) b608 (neg2 b101) (neg2 b93) (neg2 b85) b607
  exact u4x4 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b19) (neg2 b24)

theorem d17997 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b21 : ¬ v 21 := u7x0 (d17982 v h) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b444 : v 444 := u7x0 (d17996 v h) (neg2 b29) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b14 : ¬ v 14 := u10x0 (d17811 v h) b79 b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d17998 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 612 ∨ v 369 ∨ v 321 ∨ v 319 ∨ v 367 ∨ ¬ v 102 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d17999 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 612 ∨ ¬ v 3 ∨ v 123 ∨ v 7 ∨ ¬ v 21 ∨ ¬ v 14 ∨ ¬ v 102 ∨ ¬ v 20 ∨ ¬ v 444 ∨ v 508 ∨ v 59 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b33 : v 33 := u15x13 (d14273 v h) (neg2 b36) b7 (neg2 b21) b59 (neg2 b39) b508 b612 (neg2 b444) (neg2 b378) b373 (neg2 b102) (neg2 b20) (neg2 b75) b123
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33) (neg2 b39)

theorem d18001 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 5 ∨ v 60 ∨ v 6 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b422 : ¬ v 422 := u2x0 h.g25.c2216 b329
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d18002 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 14 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u6x0 (d17997 v h) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b5 : v 5 := u10x2 (d17977 v h) b101 (neg2 b208) b544 (neg2 b20) (neg2 b21) b18 b69 (neg2 b10) (neg2 b9)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b3 : v 3 := u6x3 (d15775 v h) b544 b12 (neg2 b85) (neg2 b58) b60
  have b17 : ¬ v 17 := u4x2 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b21)
  have b329 : v 329 := u7x0 (d18001 v h) b12 (neg2 b11) (neg2 b5) b60 b6 (neg2 b58)
  have b578 : ¬ v 578 := u3x0 h.g35.c3075 (neg2 b329) b18
  have b550 : ¬ v 550 := u3x0 h.g32.c2778 (neg2 b329) b18
  have b375 : ¬ v 375 := u3x0 h.g23.c2065 (neg2 b329) b2
  have b374 : ¬ v 374 := u8x2 (d11293 v h) b19 b17 b69 b550 b578 (neg2 b444) b70
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d18003 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 14 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u6x0 (d17997 v h) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b21 : ¬ v 21 := u7x0 (d18002 v h) (neg2 b14) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b33 : v 33 := u9x7 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 (neg2 b93)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g1.c87 (neg2 b7) (neg2 b33) (neg2 b36)
  have b193 : v 193 := u5x1 (d8224 v h) b35 b172 b192 (neg2 b444)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b3 : ¬ v 3 := u4x0 h.g2.c230 (neg2 b14) (neg2 b33) (neg2 b39)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b38 : ¬ v 38 := u4x2 h.g3.c250 (neg2 b12) (neg2 b14) (neg2 b39)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b144 : v 144 := u6x2 (d9809 v h) (neg2 b58) (neg2 b57) b143 b2 b142
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b34) (neg2 b39)
  have b280 : ¬ v 280 := u3x0 h.g15.c1328 (neg2 b99) b3
  have b323 : ¬ v 323 := u8x2 (d15638 v h) b3 b4 b544 (neg2 b68) (neg2 b73) b60 b18
  have b275 : ¬ v 275 := u7x6 (d10011 v h) b3 (neg2 b85) b280 b277 b276 b279
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d18004 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b29 : ¬ v 29 := u6x0 (d17997 v h) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b21 : ¬ v 21 := u7x0 (d18002 v h) (neg2 b14) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b33 : v 33 := u9x7 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 (neg2 b93)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b7 : ¬ v 7 := u7x0 (d18003 v h) (neg2 b14) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b3 : v 3 := u6x3 (d15775 v h) b544 b12 (neg2 b85) (neg2 b58) b60
  have b329 : v 329 := u7x0 (d18001 v h) b12 (neg2 b11) (neg2 b5) b60 b6 (neg2 b58)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b281 : ¬ v 281 := u7x1 (d15336 v h) (neg2 b329) b6 b576 b548 (neg2 b376) b18
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  exact u8x8 (d14895 v h) b281 (neg2 b377) (neg2 b35) (neg2 b378) b6 (neg2 b36) b8 b60

theorem d18005 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b29 : ¬ v 29 := u6x0 (d17997 v h) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b444 : v 444 := u5x3 (d7213 v h) (neg2 b476) b443 (neg2 b208) (neg2 b173)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b14 : ¬ v 14 := u6x0 (d18004 v h) b6 b18 b69 (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b21 : ¬ v 21 := u8x2 (d17979 v h) (neg2 b184) b544 b143 b18 b69 (neg2 b10) (neg2 b9)
  exact u5x5 (d10006 v h) (neg2 b100) b21 b243 b242 b241

theorem d18006 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 189 ∨ v 27 ∨ ¬ v 29 ∨ v 243 ∨ v 5 ∨ ¬ v 173 ∨ v 187 ∨ v 177 ∨ v 217 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b81 : v 81 := u8x5 (d17703 v h) (neg2 b179) b218 b243 (neg2 b173) b217 (neg2 b10) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  exact u4x4 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d18007 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 444 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b6 : v 6 := u5x0 (d18005 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b19 : ¬ v 19 := u4x2 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b21)
  have b20 : ¬ v 20 := u11x1 (d17975 v h) b94 (neg2 b21) (neg2 b29) b207 (neg2 b93) (neg2 b85) b18 (neg2 b58) (neg2 b10) (neg2 b9)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b8 : v 8 := u10x4 (d13085 v h) b19 b443 b575 b411 (neg2 b62) (neg2 b93) b576 b444 b18
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  exact u4x4 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21) (neg2 b24)

theorem d18008 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 79 ∨ ¬ v 13 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b22 : ¬ v 22 := u10x1 (d17988 v h) (neg2 b13) (neg2 b11) (neg2 b87) (neg2 b79) (neg2 b101) (neg2 b29) (neg2 b93) b575 (neg2 b9)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  exact u8x8 (d17987 v h) b22 b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543

theorem d18009 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 444 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b6 : v 6 := u5x0 (d18005 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b14 : ¬ v 14 := u13x0 (d18006 v h) b189 b27 (neg2 b29) b243 b5 (neg2 b173) b187 b177 b217 (neg2 b68) (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u6x0 (d18007 v h) b444 b18 b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b23 : v 23 := u8x0 (d17991 v h) b364 b316 (neg2 b79) b14 (neg2 b93) (neg2 b85) b575
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b20 : ¬ v 20 := u4x2 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b23)
  have b19 : v 19 := u10x0 (d13085 v h) b443 b575 b411 b8 (neg2 b62) (neg2 b93) b576 b444 b18
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b365 : ¬ v 365 := u6x2 (d10114 v h) b32 (neg2 b87) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10058 v h) b32 (neg2 b87) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d18010 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b6 : v 6 := u5x0 (d18005 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b14 : ¬ v 14 := u13x0 (d18006 v h) b189 b27 (neg2 b29) b243 b5 (neg2 b173) b187 b177 b217 (neg2 b68) (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u6x0 (d18007 v h) b444 b18 b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b212 : ¬ v 212 := u9x0 (d18008 v h) (neg2 b79) (neg2 b13) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b58) (neg2 b9)
  have b7 : ¬ v 7 := u6x0 (d18009 v h) b444 b18 b69 (neg2 b10) (neg2 b9)
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b24 : ¬ v 24 := u11x1 (d17993 v h) (neg2 b13) (neg2 b15) (neg2 b79) b14 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b575 (neg2 b9)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : v 608 := u8x3 (d17992 v h) b24 b16 (neg2 b79) (neg2 b101) (neg2 b93) (neg2 b85) b607
  exact u2x2 h.g38.c3394 (neg2 b608) b66

theorem d18011 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 208 ∨ ¬ v 9 ∨ v 101 ∨ ¬ v 20 ∨ v 5 ∨ v 18 ∨ v 69 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b544 : v 544 := u10x3 (d17977 v h) b101 (neg2 b208) b5 (neg2 b20) (neg2 b21) b18 b69 (neg2 b10) (neg2 b9)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  exact u3x3 h.g31.c2723 (neg2 b544) (neg2 b62) b8

theorem d18012 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 612 ∨ v 37 ∨ v 21 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 444 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b347 : ¬ v 347 := u8x0 (d17962 v h) b24 b612 b37 (neg2 b102) (neg2 b444) (neg2 b58) b21
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b365 : ¬ v 365 := u6x1 (d17586 v h) b24 (neg2 b68) b21 (neg2 b299) (neg2 b444)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d18013 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 142 ∨ v 16 ∨ v 612 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 2 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b144 : ¬ v 144 := u2x0 h.g9.c793 b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b369 : ¬ v 369 := u3x0 h.g22.c2010 (neg2 b92) b16
  have b321 : ¬ v 321 := u3x0 h.g18.c1638 (neg2 b92) b16
  exact u8x8 (d17998 v h) b16 b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)

theorem d18014 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 264 ∨ v 352 ∨ v 304 ∨ v 37 ∨ v 303 ∨ v 351 ∨ v 263 ∨ v 29 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b264 : ¬ v 264 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b263 : ¬ v 263 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b262 : ¬ v 262 := u2x0 h.g14.c1242 (neg2 b87)
  have b81 : ¬ v 81 := u10x0 (d17958 v h) (neg2 b87) b352 b304 b37 b303 b351 b29 b508 b507
  exact u6x6 (d9893 v h) b81 (neg2 b74) b264 b262 b29 b263

theorem d18015 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b6 : v 6 := u5x0 (d18005 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b444 : v 444 := u5x0 (d18010 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b21 : ¬ v 21 := u9x0 (d18011 v h) (neg2 b208) (neg2 b9) b101 (neg2 b20) b5 b18 b69 (neg2 b10)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  exact u17x17 (d17955 v h) (neg2 b3) b218 (neg2 b6) b123 b219 b327 b279 b243 b192 b172 b508 b7 (neg2 b444) b59 (neg2 b58) (neg2 b10) (neg2 b9)

theorem d18017 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 102 ∨ v 60 ∨ ¬ v 20 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d18018 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 32 ∨ v 40 ∨ v 580 ∨ ¬ v 94 ∨ v 29 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b509 : v 509 := u5x2 (d10123 v h) b40 (neg2 b365) b508 b507
  have b582 : ¬ v 582 := u3x0 h.g35.c3121 (neg2 b365) b32
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  exact u6x6 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94) b580

theorem d18019 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : ¬ v 86 := u3x1 h.g8.c762 (neg2 b137) b18
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b6 : v 6 := u5x0 (d18005 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b444 : v 444 := u5x0 (d18010 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b60 : ¬ v 60 := u3x1 h.g26.c2302 (neg2 b444) b18
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b21 : ¬ v 21 := u9x0 (d18011 v h) (neg2 b208) (neg2 b9) b101 (neg2 b20) b5 b18 b69 (neg2 b10)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b24 : v 24 := u8x0 (d18012 v h) b612 b37 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b3 : ¬ v 3 := u5x0 (d18015 v h) b18 b69 (neg2 b10) (neg2 b9)
  have b544 : v 544 := u11x0 (d18017 v h) b3 (neg2 b8) (neg2 b102) b60 (neg2 b20) (neg2 b93) (neg2 b85) (neg2 b58) (neg2 b10) (neg2 b9)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b22 : v 22 := u3x2 h.g26.c2305 (neg2 b444) (neg2 b64)
  have b32 : ¬ v 32 := u4x3 h.g4.c335 (neg2 b22) (neg2 b24) (neg2 b30)
  have b365 : ¬ v 365 := u7x0 (d18018 v h) b32 b40 b580 (neg2 b94) b29 (neg2 b58)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b299 : ¬ v 299 := u5x1 (d10275 v h) b37 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b582 : v 582 := u6x2 (d10210 v h) b32 (neg2 b317) b579 (neg2 b94) b580
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g35.c3119 (neg2 b582) (neg2 b347) b29

theorem d18020 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 94 ∨ ¬ v 20 ∨ ¬ v 29 ∨ ¬ v 137 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b212 : v 212 := u9x3 (d17718 v h) (neg2 b20) b218 b213 b217 (neg2 b21) (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d18021 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 310 ∨ v 358 ∨ v 12 ∨ ¬ v 11 ∨ v 544 ∨ v 34 ∨ ¬ v 20 ∨ v 159 ∨ v 158 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 543 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b78 : ¬ v 78 := u10x0 (d14170 v h) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d18022 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 87 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  exact u9x9 (d17757 v h) b31 (neg2 b87) b361 b313 b316 b364 (neg2 b93) b576 b575

theorem d18023 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 94 ∨ ¬ v 20 ∨ v 208 ∨ v 6 ∨ v 207 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b21 : ¬ v 21 := u8x0 (d18020 v h) b94 (neg2 b20) (neg2 b29) (neg2 b137) b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b7 : ¬ v 7 := u13x0 (d18021 v h) b310 b358 b12 (neg2 b11) b544 b34 (neg2 b20) b159 b158 (neg2 b93) (neg2 b85) b543
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b14 : ¬ v 14 := u8x0 (d18022 v h) (neg2 b87) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b78 : ¬ v 78 := u6x0 (d9837 v h) (neg2 b72) b184 b183 b182 b6
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d18024 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 14 ∨ v 179 ∨ ¬ v 8 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b177 : ¬ v 177 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b23 : ¬ v 23 := u4x3 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b187 : v 187 := u14x8 (d17985 v h) (neg2 b14) (neg2 b20) (neg2 b8) (neg2 b101) b21 (neg2 b29) b6 (neg2 b93) b177 (neg2 b85) (neg2 b68) (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b311 : ¬ v 311 := u8x0 (d17896 v h) b31 b23 b608 (neg2 b101) b27 b444 (neg2 b58)
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d18025 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 179 ∨ ¬ v 8 ∨ v 21 ∨ ¬ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 6 ∨ v 444 ∨ ¬ v 68 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b177 : v 177 := u15x0 (d18024 v h) (neg2 b14) b179 (neg2 b8) b21 (neg2 b20) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b6 b444 (neg2 b68) (neg2 b10) (neg2 b9)
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d18026 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 12 ∨ ¬ v 24 ∨ v 3 ∨ v 33 ∨ ¬ v 79 ∨ v 14 ∨ v 179 ∨ v 21 ∨ v 34 ∨ v 143 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 6 ∨ v 444 ∨ v 2 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b576 : ¬ v 576 := u2x0 h.g35.c3057 (neg2 b79)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b13 : ¬ v 13 := u11x0 (d17993 v h) (neg2 b24) (neg2 b15) (neg2 b79) b14 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b575 (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b508 : v 508 := u9x3 (d14471 v h) b13 b576 (neg2 b381) b21 b575 b59 b33 (neg2 b93)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b144 : v 144 := u6x2 (d9809 v h) (neg2 b58) (neg2 b57) b143 b2 b142
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b289 : ¬ v 289 := u3x0 h.g16.c1398 (neg2 b79) b19
  have b337 : ¬ v 337 := u3x0 h.g20.c1770 (neg2 b79) b19
  exact u12x12 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b292 b340 (neg2 b93) (neg2 b85) b6

theorem d18027 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 20 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b21 : ¬ v 21 := u8x0 (d18020 v h) b94 (neg2 b20) (neg2 b29) (neg2 b137) b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b8 : v 8 := u9x0 (d18023 v h) b94 (neg2 b20) b208 b6 b207 b69 (neg2 b10) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b14 : ¬ v 14 := u14x0 (d18025 v h) b179 (neg2 b8) b21 (neg2 b20) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b6 b444 (neg2 b68) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b78 : ¬ v 78 := u6x0 (d9837 v h) (neg2 b72) b184 b183 b182 b6
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b259 : v 259 := u6x2 (d9889 v h) (neg2 b79) (neg2 b73) b21 b257 b258
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b15 : ¬ v 15 := u22x0 (d18026 v h) b12 (neg2 b24) b3 b33 (neg2 b79) b14 b179 b21 b34 b143 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b6 b444 b2 (neg2 b58) b443 b59 (neg2 b9)
  have b142 : v 142 := u8x1 (d18013 v h) b15 b16 b612 (neg2 b102) (neg2 b85) b2 (neg2 b58)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  exact u8x8 (d17987 v h) b22 b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543

theorem d18028 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 310 ∨ v 358 ∨ v 12 ∨ ¬ v 11 ∨ v 544 ∨ v 154 ∨ v 153 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ ¬ v 18 ∨ v 543 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  exact u10x10 (d14170 v h) (neg2 b78) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)

theorem d18029 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 8 ∨ ¬ v 20 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b21 : ¬ v 21 := u14x0 (d18028 v h) b310 b358 b12 (neg2 b11) b544 b154 b153 (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b18) b543 (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b7 : ¬ v 7 := u13x0 (d18021 v h) b310 b358 b12 (neg2 b11) b544 b34 (neg2 b20) b159 b158 (neg2 b93) (neg2 b85) b543
  have b94 : v 94 := u7x0 (d18027 v h) (neg2 b20) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b87 : ¬ v 87 := u8x1 (d18022 v h) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b509 : ¬ v 509 := u10x1 (d17381 v h) (neg2 b323) (neg2 b18) (neg2 b68) b8 b2 (neg2 b20) b7 (neg2 b378) b444
  have b508 : v 508 := u12x4 (d12964 v h) (neg2 b378) b507 b509 b612 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b3 : v 3 := u6x3 (d15775 v h) b544 b12 (neg2 b85) (neg2 b58) b60
  have b17 : v 17 := u9x5 (d17922 v h) (neg2 b3) (neg2 b93) (neg2 b101) (neg2 b86) (neg2 b29) (neg2 b58) (neg2 b10) (neg2 b9)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d18030 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 20 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b21 : ¬ v 21 := u14x0 (d18028 v h) b310 b358 b12 (neg2 b11) b544 b154 b153 (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b18) b543 (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b14 : ¬ v 14 := u8x0 (d18029 v h) b8 (neg2 b20) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b78 : ¬ v 78 := u6x0 (d9837 v h) (neg2 b72) b184 b183 b182 b6
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g4.c356 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d18031 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b94 : v 94 := u7x0 (d18027 v h) (neg2 b20) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b8 : v 8 := u7x0 (d18030 v h) (neg2 b20) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b14 : ¬ v 14 := u14x0 (d18025 v h) b179 (neg2 b8) b21 (neg2 b20) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b6 b444 (neg2 b68) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b78 : ¬ v 78 := u6x0 (d9837 v h) (neg2 b72) b184 b183 b182 b6
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b259 : v 259 := u6x2 (d9889 v h) (neg2 b79) (neg2 b73) b21 b257 b258
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b63 : v 63 := u9x2 (d13809 v h) (neg2 b36) b444 b443 b21 (neg2 b18) (neg2 b20) (neg2 b17) (neg2 b376)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g2.c171 (neg2 b8) (neg2 b17) (neg2 b20)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b508 : v 508 := u7x2 (d17801 v h) b33 b5 b444 b21 (neg2 b58) b443
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b15 : ¬ v 15 := u22x0 (d18026 v h) b12 (neg2 b24) b3 b33 (neg2 b79) b14 b179 b21 b34 b143 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b6 b444 b2 (neg2 b58) b443 b59 (neg2 b9)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b142 : v 142 := u8x1 (d18013 v h) b15 b16 b612 (neg2 b102) (neg2 b85) b2 (neg2 b58)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  exact u4x4 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29) (neg2 b30)

theorem d18032 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 23 ∨ v 364 ∨ v 316 ∨ v 361 ∨ v 313 ∨ v 576 ∨ ¬ v 93 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d18033 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 11 ∨ v 544 ∨ v 179 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b87 : ¬ v 87 := u8x1 (d18022 v h) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b23 : ¬ v 23 := u4x2 h.g2.c196 (neg2 b14) (neg2 b16) (neg2 b24)
  have b86 : ¬ v 86 := u9x0 (d18032 v h) b23 b364 b316 b361 b313 b576 (neg2 b93) b575
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b79 : v 79 := u10x1 (d17811 v h) (neg2 b14) b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  exact u9x9 (d10522 v h) b6 b288 (neg2 b93) b19 (neg2 b79) b336 b340 b292 (neg2 b85)

theorem d18034 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 79 ∨ v 14 ∨ ¬ v 11 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 575 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  exact u8x8 (d17991 v h) b23 b364 b316 (neg2 b79) b14 (neg2 b93) (neg2 b85) b575

theorem d18035 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 319 ∨ v 367 ∨ v 32 ∨ v 20 ∨ ¬ v 102 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b317 : ¬ v 317 := u6x2 (d10058 v h) b32 (neg2 b87) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10114 v h) b32 (neg2 b87) b367 b366 b369
  have b614 : v 614 := u4x1 (d10271 v h) b317 b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d18036 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 23 ∨ ¬ v 79 ∨ v 14 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u8x8 (d17991 v h) b23 b364 b316 (neg2 b79) b14 (neg2 b93) (neg2 b85) b575

theorem d18037 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 60 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 79 ∨ v 14 ∨ v 612 ∨ v 21 ∨ v 8 ∨ v 576 ∨ ¬ v 102 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 444 ∨ ¬ v 18 ∨ v 507 ∨ v 575 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b299 : ¬ v 299 := u8x0 (d12128 v h) b576 b444 b575 b443 b23 b21 (neg2 b93)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b39 : v 39 := u8x0 (d18036 v h) b23 (neg2 b79) b14 (neg2 b102) (neg2 b93) (neg2 b85) b575
  have b34 : ¬ v 34 := u4x2 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b39)
  have b508 : v 508 := u12x4 (d12964 v h) (neg2 b378) b507 b509 b612 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  exact u3x3 h.g29.c2554 (neg2 b508) (neg2 b60) b34

theorem d18038 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 8 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b76 : v 76 := u1x0 (d17277 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b21 : ¬ v 21 := u14x0 (d18028 v h) b310 b358 b12 (neg2 b11) b544 b154 b153 (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b18) b543 (neg2 b9)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b20 : ¬ v 20 := u6x0 (d18031 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b14 : ¬ v 14 := u14x0 (d18033 v h) (neg2 b16) (neg2 b11) b544 b179 b20 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b6 (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b78 : ¬ v 78 := u6x0 (d9837 v h) (neg2 b72) b184 b183 b182 b6
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b41 : ¬ v 41 := u8x0 (d11720 v h) b164 b163 b78 (neg2 b22) (neg2 b18) (neg2 b17) (neg2 b76)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b82 : ¬ v 82 := u3x1 h.g7.c620 (neg2 b68) b41
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b13 : ¬ v 13 := u11x0 (d18034 v h) (neg2 b22) (neg2 b79) b14 (neg2 b11) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b575 (neg2 b9)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b24 : v 24 := u7x0 (d18035 v h) b319 b367 b32 b20 (neg2 b102) (neg2 b93)
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b31 : ¬ v 31 := u18x0 (d18037 v h) (neg2 b60) b4 (neg2 b26) (neg2 b79) b14 b612 b21 b8 b576 (neg2 b102) (neg2 b93) (neg2 b85) b444 (neg2 b18) b507 b575 (neg2 b378)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d18039 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 157 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ ¬ v 27 ∨ v 152 ∨ v 154 ∨ ¬ v 102 ∨ v 158 ∨ v 153 ∨ ¬ v 93 ∨ v 444 ∨ ¬ v 18 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34)
  exact u9x9 (d17882 v h) b19 (neg2 b93) b35 (neg2 b86) (neg2 b102) b289 b337 b444 b443

theorem d18040 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 23 ∨ ¬ v 86 ∨ ¬ v 14 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u9x5 (d17922 v h) (neg2 b3) (neg2 b93) (neg2 b101) (neg2 b86) (neg2 b29) (neg2 b58) (neg2 b10) (neg2 b9)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d18041 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b20 : ¬ v 20 := u6x0 (d18031 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b21 : ¬ v 21 := u14x0 (d18028 v h) b310 b358 b12 (neg2 b11) b544 b154 b153 (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b18) b543 (neg2 b9)
  have b16 : ¬ v 16 := u7x0 (d18038 v h) b8 b6 b444 b69 (neg2 b10) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b3 : ¬ v 3 := u10x0 (d18040 v h) (neg2 b23) (neg2 b86) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b35 : v 35 := u9x2 (d17882 v h) b19 (neg2 b93) (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  exact u4x4 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d18042 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 544 ∨ ¬ v 24 ∨ ¬ v 15 ∨ ¬ v 14 ∨ v 179 ∨ v 548 ∨ v 576 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 6 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b144 : v 144 := u6x2 (d9809 v h) (neg2 b58) (neg2 b57) b143 b2 b142
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b79 : ¬ v 79 := u9x4 (d10522 v h) b6 b288 (neg2 b93) b19 b336 b340 b292 (neg2 b85)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b23 : v 23 := u9x1 (d18032 v h) (neg2 b86) b364 b316 b361 b313 b576 (neg2 b93) b575
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b29) (neg2 b30)
  have b3 : ¬ v 3 := u10x0 (d18040 v h) (neg2 b23) (neg2 b86) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b358 : ¬ v 358 := u3x0 h.g21.c1926 (neg2 b99) b12
  have b310 : ¬ v 310 := u3x0 h.g17.c1554 (neg2 b99) b12
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18043 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ ¬ v 14 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b8 : v 8 := u6x0 (d18041 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b87 : ¬ v 87 := u8x1 (d18022 v h) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b20 : ¬ v 20 := u6x0 (d18031 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b21 : ¬ v 21 := u4x2 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b24)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b11 : v 11 := u14x0 (d18042 v h) b544 (neg2 b24) (neg2 b15) (neg2 b14) b179 b548 b576 (neg2 b101) (neg2 b29) b6 b69 (neg2 b10) (neg2 b9)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b78 : ¬ v 78 := u10x0 (d14170 v h) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)
  have b79 : ¬ v 79 := u8x4 (d17987 v h) b22 b544 b310 b358 (neg2 b93) (neg2 b85) b543
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b177 : v 177 := u10x6 (d17811 v h) (neg2 b14) b79 b179 b189 (neg2 b29) b187 (neg2 b58) (neg2 b10) (neg2 b9)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b23 : v 23 := u9x1 (d18032 v h) (neg2 b86) b364 b316 b361 b313 b576 (neg2 b93) b575
  have b35 : v 35 := u12x7 (d6264 v h) (neg2 b72) b339 b291 (neg2 b102) b444 b337 b289 (neg2 b86) b443 b6 b19
  have b3 : ¬ v 3 := u10x0 (d18040 v h) (neg2 b23) (neg2 b86) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  exact u3x3 h.g29.c2554 (neg2 b508) (neg2 b60) b34

theorem d18044 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 86 ∨ v 310 ∨ v 358 ∨ v 355 ∨ v 307 ∨ v 548 ∨ ¬ v 93 ∨ v 547 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18046 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 19 ∨ v 27 ∨ v 31 ∨ v 608 ∨ v 576 ∨ ¬ v 101 ∨ ¬ v 93 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b610 : ¬ v 610 := u3x0 h.g38.c3414 (neg2 b335) b27
  have b578 : ¬ v 578 := u3x0 h.g35.c3076 (neg2 b335) b19
  have b311 : ¬ v 311 := u6x1 (d10266 v h) b31 b610 b608 (neg2 b101) b607
  exact u5x5 (d10199 v h) b311 b576 b578 b575 (neg2 b93)

theorem d18047 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b8 : v 8 := u6x0 (d18041 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b20 : ¬ v 20 := u6x0 (d18031 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b87 : ¬ v 87 := u8x1 (d18022 v h) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b21 : ¬ v 21 := u4x2 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b24)
  have b544 : v 544 := u7x0 (d18043 v h) (neg2 b14) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b61 : ¬ v 61 := u3x1 h.g31.c2722 (neg2 b544) b6
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g0.c46 (neg2 b5) (neg2 b15) (neg2 b24)
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  exact u9x9 (d12741 v h) b61 b21 (neg2 b10) (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20

theorem d18048 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 79 ∨ v 14 ∨ v 608 ∨ v 179 ∨ ¬ v 101 ∨ v 6 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b144 : v 144 := u6x2 (d9809 v h) (neg2 b58) (neg2 b57) b143 b2 b142
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b15 : v 15 := u2x1 h.g9.c793 (neg2 b144)
  have b340 : ¬ v 340 := u3x0 h.g20.c1790 (neg2 b99) b6
  have b292 : ¬ v 292 := u3x0 h.g16.c1418 (neg2 b99) b6
  have b316 : ¬ v 316 := u3x0 h.g18.c1600 (neg2 b99) b14
  have b364 : ¬ v 364 := u3x0 h.g22.c1972 (neg2 b99) b14
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b19 : v 19 := u9x3 (d10522 v h) b6 b288 (neg2 b93) (neg2 b79) b336 b340 b292 (neg2 b85)
  have b23 : v 23 := u8x0 (d17991 v h) b364 b316 (neg2 b79) b14 (neg2 b93) (neg2 b85) b575
  have b24 : v 24 := u8x0 (d17992 v h) b16 (neg2 b79) b608 (neg2 b101) (neg2 b93) (neg2 b85) b607
  have b5 : ¬ v 5 := u4x0 h.g0.c46 (neg2 b15) (neg2 b19) (neg2 b24)
  have b13 : ¬ v 13 := u4x0 h.g0.c56 (neg2 b15) (neg2 b23) (neg2 b24)
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  exact u2x2 h.g10.c928 (neg2 b178) b13

theorem d18049 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 11 ∨ ¬ v 79 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 85 ∨ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  exact u9x9 (d10522 v h) b6 b288 (neg2 b93) b19 (neg2 b79) b336 b340 b292 (neg2 b85)

theorem d18050 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 87 ∨ v 361 ∨ v 313 ∨ v 576 ∨ ¬ v 101 ∨ ¬ v 93 ∨ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  exact u9x9 (d17757 v h) b31 (neg2 b87) b361 b313 b316 b364 (neg2 b93) b576 b575

theorem d18051 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 16 ∨ v 34 ∨ v 612 ∨ v 4 ∨ v 544 ∨ ¬ v 102 ∨ ¬ v 85 ∨ v 543 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b317 : ¬ v 317 := u6x0 (d10138 v h) b16 b546 b544 b543 (neg2 b85)
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d18052 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b92 : ¬ v 92 := u3x1 h.g10.c907 (neg2 b173) b6
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d16465 v h) b208 b207 (neg2 b75)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b20 : ¬ v 20 := u6x0 (d18031 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b8 : v 8 := u6x0 (d18041 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b14 : ¬ v 14 := u6x0 (d18047 v h) b6 b444 b69 (neg2 b10) (neg2 b9)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b79 : v 79 := u6x0 (d9836 v h) (neg2 b72) b184 b183 b182 b6
  have b78 : ¬ v 78 := u6x0 (d9837 v h) (neg2 b72) b184 b183 b182 b6
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b11 : v 11 := u10x0 (d18048 v h) (neg2 b79) b14 b608 b179 (neg2 b101) b6 b69 (neg2 b10) (neg2 b9)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b21 : ¬ v 21 := u14x0 (d18028 v h) b310 b358 b12 (neg2 b11) b544 b154 b153 (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b18) b543 (neg2 b9)
  have b22 : v 22 := u8x0 (d17987 v h) b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b349 : ¬ v 349 := u3x0 h.g21.c1860 (neg2 b79) b21
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  have b13 : ¬ v 13 := u11x0 (d18034 v h) (neg2 b22) (neg2 b79) b14 (neg2 b11) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b575 (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b5 : ¬ v 5 := u10x0 (d18049 v h) (neg2 b22) (neg2 b11) (neg2 b79) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b6 (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b508 : v 508 := u12x1 (d6374 v h) (neg2 b86) b303 b351 b21 b304 b352 b301 b349 b507 b348 b300
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c55 (neg2 b11) (neg2 b22) (neg2 b24)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b31 : v 31 := u8x0 (d18050 v h) (neg2 b87) b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b39 : v 39 := u8x0 (d18036 v h) b23 (neg2 b79) b14 (neg2 b102) (neg2 b93) (neg2 b85) b575
  have b34 : ¬ v 34 := u4x2 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b39)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b3 : v 3 := u6x3 (d15775 v h) b544 b12 (neg2 b85) (neg2 b58) b60
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b329 : ¬ v 329 := u9x0 (d18051 v h) b16 b34 b612 b4 b544 (neg2 b102) (neg2 b85) b543
  have b19 : ¬ v 19 := u8x5 (d14569 v h) b329 (neg2 b382) (neg2 b377) b16 (neg2 b24) b6 b60
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b35 : v 35 := u9x2 (d17882 v h) b19 (neg2 b93) (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b27 : v 27 := u10x1 (d14136 v h) (neg2 b58) (neg2 b87) b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  exact u4x4 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35) (neg2 b39)

theorem d18053 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 14 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b19 : ¬ v 19 := u10x1 (d17890 v h) (neg2 b14) (neg2 b101) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  exact u9x9 (d17888 v h) b19 b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443

theorem d18054 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b87 : ¬ v 87 := u8x1 (d18022 v h) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b58) (neg2 b10) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b86 : ¬ v 86 := u9x0 (d18053 v h) (neg2 b14) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b243 : v 243 := u13x4 (d18006 v h) (neg2 b14) b189 b27 (neg2 b29) b5 (neg2 b173) b187 b177 b217 (neg2 b68) (neg2 b10) (neg2 b9)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  exact u4x4 (d10312 v h) (neg2 b243) b208 b207 b206

theorem d18055 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 31 ∨ v 608 ∨ v 576 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 93 ∨ v 444 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b311 : ¬ v 311 := u8x0 (d17896 v h) b31 b23 b608 (neg2 b101) b27 b444 (neg2 b58)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b445 : v 445 := u5x2 (d10348 v h) b23 (neg2 b359) b443 b444
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d18057 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 79 ∨ v 608 ∨ v 7 ∨ v 20 ∨ v 179 ∨ v 213 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 5 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  exact u6x6 (d9864 v h) b80 (neg2 b73) b224 b223 b20 b222

theorem d18058 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 8 ∨ v 208 ∨ v 207 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b45 : v 45 := u5x1 (d10003 v h) (neg2 b103) b243 b242 b241
  have b44 : v 44 := u5x0 (d10314 v h) (neg2 b103) b208 b207 b206
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44) (neg2 b45)

theorem d18059 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 8 ∨ v 208 ∨ v 207 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b52 : v 52 := u5x0 (d10315 v h) (neg2 b104) b208 b207 b206
  exact u4x4 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b52) (neg2 b53)

theorem d18060 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 364 ∨ v 316 ∨ v 576 ∨ ¬ v 85 ∨ v 14 ∨ ¬ v 93 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  exact u2x2 h.g35.c3073 (neg2 b578) b359

theorem d18061 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 188 ∨ v 608 ∨ v 7 ∨ v 20 ∨ v 179 ∨ v 213 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 5 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b11 : v 11 := u16x0 (d18057 v h) b79 b608 b7 b20 b179 b213 (neg2 b101) b27 (neg2 b29) (neg2 b93) b5 b444 (neg2 b58) b443 (neg2 b9)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  exact u2x2 h.g11.c953 (neg2 b187) b30

theorem d18062 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 20 ∨ v 179 ∨ ¬ v 85 ∨ v 213 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b13 : v 13 := u8x0 (d18060 v h) b364 b316 b576 (neg2 b85) b14 (neg2 b93) (neg2 b58)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b79 : v 79 := u16x0 (d18061 v h) b188 b608 b7 b20 b179 b213 (neg2 b101) b27 (neg2 b29) (neg2 b93) b5 b444 (neg2 b58) b443 (neg2 b9)
  have b212 : ¬ v 212 := u9x0 (d18008 v h) (neg2 b79) (neg2 b13) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b58) (neg2 b9)
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b24 : v 24 := u8x0 (d17992 v h) b16 (neg2 b79) b608 (neg2 b101) (neg2 b93) (neg2 b85) b607
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  exact u4x4 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23) (neg2 b24)

theorem d18063 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 179 ∨ ¬ v 85 ∨ v 213 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b8 : ¬ v 8 := u13x0 (d18062 v h) b20 b179 (neg2 b85) b213 b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b24 : v 24 := u7x0 (d18035 v h) b319 b367 b32 b20 (neg2 b102) (neg2 b93)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b21 : ¬ v 21 := u4x2 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b24)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b86 : ¬ v 86 := u9x4 (d17888 v h) b19 b292 b340 (neg2 b93) b289 b337 b444 b443
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b457 : v 457 := u5x3 (d9933 v h) (neg2 b62) (neg2 b378) b20 b458
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d18064 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 20 ∨ v 179 ∨ ¬ v 85 ∨ v 213 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b86 : ¬ v 86 := u9x3 (d17882 v h) b19 (neg2 b93) b35 (neg2 b102) b289 b337 b444 b443
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b24 : v 24 := u8x0 (d17992 v h) b16 (neg2 b79) b608 (neg2 b101) (neg2 b93) (neg2 b85) b607
  exact u11x11 (d17993 v h) (neg2 b13) (neg2 b24) (neg2 b15) (neg2 b79) b14 (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) b575 (neg2 b9)

theorem d18065 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 608 ∨ v 214 ∨ ¬ v 20 ∨ ¬ v 85 ∨ v 213 ∨ v 14 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b13 : v 13 := u8x0 (d18060 v h) b364 b316 b576 (neg2 b85) b14 (neg2 b93) (neg2 b58)
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b7 : ¬ v 7 := u4x0 h.g0.c49 (neg2 b13) (neg2 b20) (neg2 b23)
  have b212 : v 212 := u6x4 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b214
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b79 : ¬ v 79 := u9x1 (d18008 v h) (neg2 b212) (neg2 b13) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b85) (neg2 b58) (neg2 b9)
  have b187 : ¬ v 187 := u2x0 h.g11.c952 (neg2 b87)
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d18066 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 85 ∨ v 213 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : ¬ v 179 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b20 : v 20 := u12x0 (d18063 v h) b179 (neg2 b85) b213 b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b8 : ¬ v 8 := u13x0 (d18064 v h) (neg2 b20) b179 (neg2 b85) b213 (neg2 b102) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b31 : v 31 := u15x0 (d18065 v h) b608 b214 (neg2 b20) (neg2 b85) b213 b14 (neg2 b101) b27 (neg2 b29) (neg2 b93) b444 (neg2 b58) b443 (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  exact u10x10 (d17894 v h) (neg2 b16) (neg2 b19) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b102) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)

theorem d18067 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b179 : v 179 := u11x0 (d18066 v h) (neg2 b85) b213 b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b20 : v 20 := u3x1 (d9050 v h) (neg2 b173) (neg2 b100)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d18068 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 15 ∨ v 358 ∨ v 310 ∨ v 608 ∨ v 7 ∨ ¬ v 24 ∨ v 179 ∨ v 20 ∨ v 213 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 5 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b79 : v 79 := u16x0 (d18061 v h) b188 b608 b7 b20 b179 b213 (neg2 b101) b27 (neg2 b29) (neg2 b93) b5 b444 (neg2 b58) b443 (neg2 b9)
  have b13 : ¬ v 13 := u4x0 h.g0.c56 (neg2 b15) (neg2 b23) (neg2 b24)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  exact u9x9 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 (neg2 b93) b547

theorem d18069 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 560 ∨ v 12 ∨ ¬ v 99 ∨ v 313 ∨ v 600 ∨ v 316 ∨ v 14 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b89 : v 89 := u5x0 (d10049 v h) b316 b312 b313 (neg2 b311)
  have b602 : v 602 := u6x2 (d10250 v h) b14 (neg2 b311) b600 (neg2 b99) b599
  have b353 : v 353 := u4x0 (d10167 v h) (neg2 b89) b559 b560
  exact u3x3 h.g37.c3335 (neg2 b602) (neg2 b353) b12

theorem d18070 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 20 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b85 : ¬ v 85 := u10x0 (d18067 v h) (neg2 b173) b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b599 : ¬ v 599 := u2x0 h.g37.c3298 (neg2 b58)
  have b563 : ¬ v 563 := u2x0 h.g33.c2910 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b600 : ¬ v 600 := u2x0 h.g37.c3312 b66
  have b31 : v 31 := u19x0 (d18068 v h) (neg2 b15) b358 b310 b608 b7 (neg2 b24) b179 b20 b213 (neg2 b101) b27 (neg2 b29) (neg2 b93) b5 b444 (neg2 b58) b443 (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b144 : v 144 := u6x2 (d9809 v h) (neg2 b58) (neg2 b57) b143 b2 b142
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b99 : v 99 := u2x1 h.g9.c791 (neg2 b144)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b564 : ¬ v 564 := u2x0 h.g33.c2924 b64
  have b311 : ¬ v 311 := u9x0 (d18069 v h) b560 b12 (neg2 b99) b313 b600 b316 b14 (neg2 b58)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  have b602 : ¬ v 602 := u3x0 h.g37.c3336 (neg2 b359) b14
  have b305 : v 305 := u4x0 (d10175 v h) (neg2 b90) b564 b563
  exact u6x6 (d10248 v h) b12 (neg2 b305) b602 b600 (neg2 b99) b599

theorem d18071 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 173 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b85 : ¬ v 85 := u10x0 (d18067 v h) (neg2 b173) b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b8 : ¬ v 8 := u11x0 (d18070 v h) b20 (neg2 b173) b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b21 : ¬ v 21 := u4x2 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b24)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b508 : v 508 := u12x8 (d13630 v h) (neg2 b378) b443 b444 b548 b576 (neg2 b75) b21 b19 b507 b20 (neg2 b93)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b335 : ¬ v 335 := u9x0 (d18046 v h) b19 b27 b31 b608 b576 (neg2 b101) (neg2 b93) (neg2 b58)
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  have b457 : v 457 := u5x3 (d9933 v h) (neg2 b62) (neg2 b378) b20 b458
  have b461 : v 461 := u5x3 (d9937 v h) (neg2 b63) (neg2 b379) b21 b462
  have b44 : v 44 := u2x1 h.g27.c2352 (neg2 b457)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d18072 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 179 ∨ ¬ v 20 ∨ v 291 ∨ v 339 ∨ v 213 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b21 : ¬ v 21 := u9x5 (d17718 v h) (neg2 b20) b218 b213 b212 b217 (neg2 b58) (neg2 b10) (neg2 b9)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b86 : ¬ v 86 := u9x4 (d17888 v h) b19 b292 b340 (neg2 b93) b289 b337 b444 b443
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b259 : v 259 := u6x2 (d9889 v h) (neg2 b79) (neg2 b73) b21 b257 b258
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23) (neg2 b24)

theorem d18073 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b85 : ¬ v 85 := u10x0 (d18067 v h) (neg2 b173) b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b20 : v 20 := u10x0 (d18071 v h) (neg2 b173) b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u9x5 (d17718 v h) (neg2 b20) b218 b213 b212 b217 (neg2 b58) (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b8 : ¬ v 8 := u14x0 (d18072 v h) b179 (neg2 b20) b291 b339 b213 (neg2 b102) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  exact u10x10 (d18055 v h) b23 b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443

theorem d18074 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 23 ∨ v 188 ∨ v 358 ∨ v 310 ∨ ¬ v 13 ∨ ¬ v 85 ∨ v 189 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 543 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x2 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b23)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  exact u8x8 (d17987 v h) b22 b544 b310 b358 (neg2 b79) (neg2 b93) (neg2 b85) b543

theorem d18075 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b173 : ¬ v 173 := u9x0 (d18073 v h) b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b12 : ¬ v 12 := u10x0 (d17892 v h) (neg2 b19) (neg2 b101) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b16 : ¬ v 16 := u10x0 (d17894 v h) (neg2 b19) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b102) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b213 : v 213 := u11x2 (d18066 v h) b179 (neg2 b85) b208 (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b20 : ¬ v 20 := u4x3 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b19)
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b23 : v 23 := u10x0 (d18055 v h) b31 b608 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b15 : ¬ v 15 := u4x1 h.g0.c56 (neg2 b13) (neg2 b23) (neg2 b24)
  have b144 : ¬ v 144 := u2x0 h.g9.c793 b15
  have b11 : ¬ v 11 := u13x0 (d18074 v h) (neg2 b23) b188 b358 b310 (neg2 b13) (neg2 b85) b189 b27 (neg2 b29) (neg2 b93) b543 (neg2 b9)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b612 : v 612 := u8x3 (d18013 v h) b15 b142 b16 (neg2 b102) (neg2 b85) b2 (neg2 b58)
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b544 : ¬ v 544 := u3x0 h.g31.c2726 (neg2 b66) b16
  exact u10x10 (d14175 v h) (neg2 b92) b355 b307 b12 b310 b358 (neg2 b85) b543 b544 (neg2 b62)

theorem d18076 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b14 : ¬ v 14 := u8x0 (d18054 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b208 : v 208 := u8x0 (d18075 v h) (neg2 b101) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b219 : v 219 := u6x3 (d17957 v h) b8 b136 b218 (neg2 b208) (neg2 b68)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u10x10 (d17894 v h) (neg2 b16) (neg2 b19) (neg2 b93) (neg2 b29) (neg2 b86) (neg2 b102) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)

theorem d18077 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 208 ∨ ¬ v 93 ∨ v 289 ∨ v 337 ∨ ¬ v 6 ∨ v 444 ∨ v 443 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b102 : ¬ v 102 := u9x4 (d17882 v h) b19 (neg2 b93) b35 (neg2 b86) b289 b337 b444 b443
  exact u4x4 (d10000 v h) b102 b243 b242 b241

theorem d18078 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b101 : ¬ v 101 := u7x0 (d18076 v h) (neg2 b29) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b8 : ¬ v 8 := u9x0 (d18077 v h) (neg2 b208) (neg2 b93) b289 b337 (neg2 b6) b444 b443 (neg2 b10)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b21 : ¬ v 21 := u8x4 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b20) (neg2 b476) b212
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b79 : ¬ v 79 := u8x4 (d17987 v h) b22 b544 b310 b358 (neg2 b93) (neg2 b85) b543
  exact u6x6 (d9841 v h) b79 (neg2 b74) b189 b188 b187 b27

theorem d18079 (v : Nat → Prop) (h : Inputs v) : v 212 ∨ ¬ v 14 ∨ ¬ v 85 ∨ v 158 ∨ v 214 ∨ v 544 ∨ v 34 ∨ v 243 ∨ ¬ v 20 ∨ ¬ v 93 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : ¬ v 212 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b21 : ¬ v 21 := u8x4 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b20) (neg2 b476) b212
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  have b78 : ¬ v 78 := u10x0 (d14170 v h) b310 b358 b22 b12 (neg2 b85) b543 b544 (neg2 b62) (neg2 b93)
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d18080 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b29 : ¬ v 29 := u6x0 (d18078 v h) (neg2 b93) b444 b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b173 : ¬ v 173 := u5x4 (d7213 v h) (neg2 b476) b443 (neg2 b208) b444
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b8 : ¬ v 8 := u9x0 (d18077 v h) (neg2 b208) (neg2 b93) b289 b337 (neg2 b6) b444 b443 (neg2 b10)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b212 : v 212 := u14x0 (d18079 v h) (neg2 b14) (neg2 b85) b158 b214 b544 b34 b243 (neg2 b20) (neg2 b93) b5 (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b27 : v 27 := u3x2 h.g10.c901 (neg2 b172) (neg2 b87)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b35 : v 35 := u9x2 (d17882 v h) b19 (neg2 b93) (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u9x9 (d17757 v h) b31 (neg2 b87) b361 b313 b316 b364 (neg2 b93) b576 b575

theorem d18081 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 60 ∨ v 78 ∨ v 158 ∨ ¬ v 15 ∨ v 35 ∨ ¬ v 11 ∨ ¬ v 102 ∨ v 444 ∨ ¬ v 377 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b40 : v 40 := u8x7 (d5263 v h) (neg2 b60) b443 (neg2 b377) b444 (neg2 b102) b34 b35
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g1.c111 (neg2 b11) (neg2 b15) (neg2 b38) (neg2 b40)

theorem d18082 (v : Nat → Prop) (h : Inputs v) : v 65 ∨ v 307 ∨ v 355 ∨ v 359 ∨ v 311 ∨ v 310 ∨ v 358 ∨ v 548 ∨ ¬ v 86 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : ¬ v 65 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b305 : ¬ v 305 := u5x2 (d10042 v h) b96 b310 b307 b306
  have b353 : ¬ v 353 := u5x3 (d10098 v h) b97 b354 b355 b358
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18083 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 65 ∨ v 158 ∨ v 153 ∨ ¬ v 24 ∨ ¬ v 31 ∨ v 612 ∨ ¬ v 15 ∨ v 35 ∨ v 544 ∨ v 152 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 102 ∨ v 154 ∨ ¬ v 85 ∨ v 444 ∨ ¬ v 18 ∨ v 443 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b34 : v 34 := u11x0 (d18081 v h) (neg2 b60) b78 b158 (neg2 b15) b35 (neg2 b11) (neg2 b102) b444 (neg2 b377) b443
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b40 : ¬ v 40 := u4x3 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b34)
  have b508 : ¬ v 508 := u3x0 h.g29.c2558 (neg2 b65) b39
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d18085 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 4 ∨ ¬ v 508 ∨ v 612 ∨ v 16 ∨ ¬ v 15 ∨ v 544 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b329 : ¬ v 329 := u9x0 (d18051 v h) b16 b34 b612 b4 b544 (neg2 b102) (neg2 b85) b543
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b442 : ¬ v 442 := u2x0 h.g26.c2271 b329
  have b433 : v 433 := u5x4 (d9916 v h) b60 (neg2 b380) b12 b434
  have b441 : v 441 := u5x4 (d9924 v h) b60 (neg2 b382) b442 b16
  have b46 : v 46 := u2x1 h.g25.c2248 (neg2 b433)
  have b48 : v 48 := u2x1 h.g25.c2270 (neg2 b441)
  exact u4x4 h.g1.c139 (neg2 b11) (neg2 b15) (neg2 b46) (neg2 b48)

theorem d18087 (v : Nat → Prop) (h : Inputs v) : ¬ v 588 ∨ ¬ v 63 ∨ ¬ v 8 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b588 : v 588 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b44 : v 44 := u3x2 h.g36.c3184 (neg2 b588) (neg2 b62)
  have b45 : v 45 := u3x2 h.g36.c3185 (neg2 b588) (neg2 b63)
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b44) (neg2 b45)

theorem d18088 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 13 ∨ v 364 ∨ v 316 ∨ v 286 ∨ ¬ v 8 ∨ v 310 ∨ v 358 ∨ ¬ v 11 ∨ ¬ v 79 ∨ ¬ v 102 ∨ v 20 ∨ v 154 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b21 : ¬ v 21 := u9x6 (d17681 v h) (neg2 b31) b212 b7 (neg2 b29) b222 b20 (neg2 b58) (neg2 b9)
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b92 : ¬ v 92 := u10x0 (d14175 v h) b355 b307 b12 b310 b358 (neg2 b85) b543 b544 (neg2 b62)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b65 : v 65 := u10x0 (d18082 v h) b307 b355 b359 b311 b310 b358 b548 (neg2 b86) (neg2 b58)
  have b3 : v 3 := u20x0 (d18083 v h) (neg2 b65) b158 b153 (neg2 b24) (neg2 b31) b612 (neg2 b15) b35 b544 b152 b12 (neg2 b11) (neg2 b102) b154 (neg2 b85) b444 (neg2 b18) b443 (neg2 b68)
  have b508 : v 508 := u8x1 (d17880 v h) (neg2 b79) (neg2 b3) (neg2 b86) (neg2 b6) b444 (neg2 b68) b21
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  have b34 : v 34 := u12x0 (d18085 v h) b4 (neg2 b508) b612 b16 (neg2 b15) b544 b12 (neg2 b11) (neg2 b102) (neg2 b85) (neg2 b58)
  have b26 : ¬ v 26 := u4x0 h.g5.c432 (neg2 b31) (neg2 b34) (neg2 b39)
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b588 : ¬ v 588 := u4x0 (d18087 v h) (neg2 b63) (neg2 b8) (neg2 b10)
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b305 : ¬ v 305 := u5x2 (d10042 v h) b96 b310 b307 b306
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u3x1 h.g25.c2195 (neg2 b414) b12
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18089 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 65 ∨ ¬ v 15 ∨ v 361 ∨ v 313 ∨ v 364 ∨ v 316 ∨ v 580 ∨ v 310 ∨ v 358 ∨ ¬ v 11 ∨ ¬ v 79 ∨ v 20 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b94 : ¬ v 94 := u5x3 (d10207 v h) b311 b582 b579 b580
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  exact u10x10 (d18082 v h) b65 b307 b355 b359 b311 b310 b358 b548 (neg2 b86) (neg2 b58)

theorem d18090 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 307 ∨ v 355 ∨ v 31 ∨ v 361 ∨ v 364 ∨ v 608 ∨ v 30 ∨ v 548 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 86 ∨ v 444 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b311 : ¬ v 311 := u8x0 (d17896 v h) b31 b23 b608 (neg2 b101) b27 b444 (neg2 b58)
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  exact u10x10 (d18082 v h) b65 b307 b355 b359 b311 b310 b358 b548 (neg2 b86) (neg2 b58)

theorem d18091 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 31 ∨ v 313 ∨ v 316 ∨ v 608 ∨ v 30 ∨ ¬ v 101 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b560 : ¬ v 560 := u2x0 h.g33.c2882 b64
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b559 : ¬ v 559 := u2x0 h.g33.c2868 (neg2 b58)
  have b610 : v 610 := u6x2 (d10266 v h) b31 (neg2 b311) b608 (neg2 b101) b607
  have b89 : v 89 := u5x0 (d10049 v h) b316 b312 b313 (neg2 b311)
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  exact u4x4 (d10167 v h) b353 (neg2 b89) b559 b560

theorem d18092 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 311 ∨ ¬ v 14 ∨ v 31 ∨ v 13 ∨ v 364 ∨ v 608 ∨ v 30 ∨ ¬ v 79 ∨ v 548 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 86 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b23 : v 23 := u14x0 (d18090 v h) b307 b355 b31 b361 b364 b608 b30 b548 (neg2 b101) b27 (neg2 b86) b444 (neg2 b58)
  have b3 : ¬ v 3 := u4x0 h.g2.c174 (neg2 b14) (neg2 b17) (neg2 b23)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b359 : v 359 := u10x3 (d18082 v h) b65 b307 b355 b311 b310 b358 b548 (neg2 b86) (neg2 b58)
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  exact u6x6 (d4432 v h) (neg2 b58) b375 b608 b25 b610 (neg2 b101)

theorem d18093 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 8 ∨ v 208 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b286 : ¬ v 286 := u2x0 h.g15.c1371 b103
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b214 : v 214 := u6x5 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b31 : ¬ v 31 := u18x0 (d18088 v h) b13 b364 b316 b286 (neg2 b8) b310 b358 (neg2 b11) (neg2 b79) (neg2 b102) b20 b154 (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b14 : v 14 := u16x0 (d18089 v h) b65 (neg2 b15) b361 b313 b364 b316 b580 b310 b358 (neg2 b11) (neg2 b79) b20 (neg2 b85) (neg2 b86) (neg2 b58)
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b22 : v 22 := u16x0 (d18092 v h) b311 (neg2 b14) b31 b13 b364 b608 b30 (neg2 b79) b548 (neg2 b101) b27 (neg2 b86) b444 (neg2 b18) (neg2 b68)
  have b24 : ¬ v 24 := u4x3 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b22)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b321 : v 321 := u8x3 (d17998 v h) b16 b612 b369 b319 b367 (neg2 b102) (neg2 b85)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  exact u3x3 h.g18.c1640 (neg2 b321) (neg2 b94) b32

theorem d18094 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 15 ∨ v 65 ∨ v 14 ∨ v 364 ∨ v 316 ∨ v 580 ∨ v 310 ∨ v 358 ∨ ¬ v 11 ∨ ¬ v 79 ∨ v 20 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b313 : ¬ v 313 := u3x0 h.g18.c1579 (neg2 b79) b23
  have b361 : ¬ v 361 := u3x0 h.g22.c1951 (neg2 b79) b23
  exact u16x16 (d18089 v h) b14 b65 (neg2 b15) b361 b313 b364 b316 b580 b310 b358 (neg2 b11) (neg2 b79) b20 (neg2 b85) (neg2 b86) (neg2 b58)

theorem d18095 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 13 ∨ v 364 ∨ v 316 ∨ v 580 ∨ v 310 ∨ v 358 ∨ ¬ v 11 ∨ ¬ v 79 ∨ ¬ v 102 ∨ v 20 ∨ ¬ v 29 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b23 : v 23 := u15x0 (d18094 v h) (neg2 b15) b65 b14 b364 b316 b580 b310 b358 (neg2 b11) (neg2 b79) b20 (neg2 b85) (neg2 b86) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  exact u8x8 (d17998 v h) b16 b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)

theorem d18096 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 94 ∨ v 319 ∨ v 367 ∨ ¬ v 102 ∨ ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  exact u8x8 (d17998 v h) b16 b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)

theorem d18097 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 208 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b103 : ¬ v 103 := u5x0 (d18058 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b104 : ¬ v 104 := u5x0 (d18059 v h) (neg2 b8) b208 b207 (neg2 b10)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b13 : v 13 := u10x0 (d18093 v h) (neg2 b8) b208 b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b15 : ¬ v 15 := u17x0 (d18095 v h) (neg2 b13) b364 b316 b580 b310 b358 (neg2 b11) (neg2 b79) (neg2 b102) b20 (neg2 b29) (neg2 b85) (neg2 b86) (neg2 b58) (neg2 b10) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b3 : ¬ v 3 := u10x0 (d17911 v h) (neg2 b19) (neg2 b101) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b24 : ¬ v 24 := u10x0 (d18096 v h) (neg2 b26) (neg2 b19) (neg2 b94) b319 b367 (neg2 b102) (neg2 b85) (neg2 b6) (neg2 b18)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b22 : ¬ v 22 := u4x2 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b23)
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b353 : ¬ v 353 := u6x4 (d10099 v h) b30 (neg2 b94) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d18098 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 16 ∨ v 361 ∨ v 313 ∨ ¬ v 31 ∨ v 544 ∨ v 12 ∨ ¬ v 17 ∨ ¬ v 102 ∨ v 20 ∨ v 292 ∨ v 340 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  have b21 : ¬ v 21 := u4x2 h.g2.c193 (neg2 b10) (neg2 b16) (neg2 b24)
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b39 : ¬ v 39 := u4x3 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b34)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b311 : ¬ v 311 := u6x5 (d10053 v h) b23 (neg2 b86) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10110 v h) b23 (neg2 b86) b364 b361 b360
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  exact u12x12 (d5256 v h) b19 b339 b291 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288

theorem d18099 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 208 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b8 : ¬ v 8 := u9x0 (d18097 v h) b208 b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : ¬ v 24 := u22x0 (d18098 v h) (neg2 b16) b361 b313 (neg2 b31) b544 b12 (neg2 b17) (neg2 b102) b20 b292 b340 (neg2 b85) (neg2 b86) b289 b337 (neg2 b6) b444 (neg2 b18) (neg2 b58) b443 (neg2 b10)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b26 : ¬ v 26 := u4x2 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b31)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b3 : ¬ v 3 := u10x0 (d17911 v h) (neg2 b19) (neg2 b101) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  exact u6x6 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58) b60

theorem d18100 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 24 ∨ v 13 ∨ v 31 ∨ ¬ v 11 ∨ ¬ v 79 ∨ v 20 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 68 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b14 : v 14 := u16x0 (d18089 v h) b65 (neg2 b15) b361 b313 b364 b316 b580 b310 b358 (neg2 b11) (neg2 b79) b20 (neg2 b85) (neg2 b86) (neg2 b58)
  have b22 : ¬ v 22 := u4x2 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  exact u16x16 (d18092 v h) b22 b311 (neg2 b14) b31 b13 b364 b608 b30 (neg2 b79) b548 (neg2 b101) b27 (neg2 b86) b444 (neg2 b18) (neg2 b68)

theorem d18101 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 339 ∨ ¬ v 24 ∨ v 361 ∨ v 588 ∨ v 364 ∨ v 8 ∨ ¬ v 79 ∨ v 292 ∨ v 340 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 6 ∨ v 587 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b19 : ¬ v 19 := u4x2 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b24)
  exact u9x9 (d10521 v h) (neg2 b79) b336 (neg2 b86) b19 b340 b292 b288 b291 b339

theorem d18102 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 14 ∨ ¬ v 24 ∨ v 361 ∨ v 313 ∨ v 580 ∨ v 364 ∨ v 316 ∨ v 8 ∨ v 217 ∨ ¬ v 86 ∨ ¬ v 6 ∨ v 579 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b94 : ¬ v 94 := u11x6 (d5087 v h) b23 b316 b364 b360 b312 b580 b361 b313 b579 (neg2 b86)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d18103 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 13 ∨ v 31 ∨ v 8 ∨ ¬ v 11 ∨ ¬ v 79 ∨ v 20 ∨ ¬ v 101 ∨ v 212 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 18 ∨ v 443 ∨ ¬ v 68 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b15 : ¬ v 15 := u16x0 (d18100 v h) (neg2 b24) b13 b31 (neg2 b11) (neg2 b79) b20 (neg2 b101) b27 (neg2 b29) (neg2 b85) (neg2 b86) b444 (neg2 b18) (neg2 b68) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b14 : v 14 := u14x0 (d18101 v h) b339 (neg2 b24) b361 b588 b364 b8 (neg2 b79) b292 b340 (neg2 b85) (neg2 b86) (neg2 b6) b587
  have b19 : ¬ v 19 := u13x0 (d18102 v h) (neg2 b14) (neg2 b24) b361 b313 b580 b364 b316 b8 b217 (neg2 b86) (neg2 b6) b579
  have b291 : v 291 := u12x2 (d5256 v h) b19 b339 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  have b335 : ¬ v 335 := u7x4 (d10080 v h) b19 (neg2 b86) b340 b337 b339 b336
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b359 : v 359 := u4x0 (d10223 v h) (neg2 b96) b587 b588
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d18104 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 208 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b31 : ¬ v 31 := u9x0 (d18099 v h) b208 b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b8 : ¬ v 8 := u9x0 (d18097 v h) b208 b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b24 : ¬ v 24 := u21x0 (d18103 v h) b13 b31 b8 (neg2 b11) (neg2 b79) b20 (neg2 b101) b212 b27 (neg2 b29) (neg2 b85) (neg2 b86) b289 b337 (neg2 b6) b444 (neg2 b18) b443 (neg2 b68) (neg2 b9)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b258 : v 258 := u6x5 (d9889 v h) (neg2 b79) (neg2 b73) b259 b21 b257
  have b95 : ¬ v 95 := u9x7 (d17913 v h) b31 b584 b361 b313 (neg2 b85) b14 (neg2 b101) b583
  exact u2x2 h.g14.c1230 (neg2 b258) b95

theorem d18105 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 608 ∨ v 14 ∨ v 31 ∨ v 30 ∨ ¬ v 101 ∨ ¬ v 85 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b610 : v 610 := u6x2 (d10266 v h) b31 (neg2 b311) b608 (neg2 b101) b607
  have b546 : v 546 := u6x2 (d10137 v h) b14 (neg2 b311) b544 b543 (neg2 b85)
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d18106 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 339 ∨ v 608 ∨ v 31 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ v 444 ∨ v 607 ∨ v 587 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b291 : v 291 := u12x2 (d5256 v h) b19 b339 (neg2 b86) b444 b340 b292 b289 b337 b443 b336 b288
  have b335 : ¬ v 335 := u7x4 (d10080 v h) b19 (neg2 b86) b340 b337 b339 b336
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b359 : v 359 := u4x0 (d10223 v h) (neg2 b96) b587 b588
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  exact u6x6 (d10268 v h) b27 (neg2 b287) b610 b608 (neg2 b101) b607

theorem d18107 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b8 : ¬ v 8 := u9x0 (d18097 v h) b208 b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b31 : ¬ v 31 := u9x0 (d18099 v h) b208 b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b13 : v 13 := u9x0 (d18104 v h) b208 b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b15 : ¬ v 15 := u17x0 (d18095 v h) (neg2 b13) b364 b316 b580 b310 b358 (neg2 b11) (neg2 b79) (neg2 b102) b20 (neg2 b29) (neg2 b85) (neg2 b86) (neg2 b58) (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b311 : ¬ v 311 := u8x0 (d18105 v h) b608 b14 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b19 : v 19 := u13x0 (d18106 v h) b339 b608 b31 (neg2 b101) b27 (neg2 b86) b289 b337 b444 b607 b587 b443
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  exact u6x6 (d10060 v h) b24 (neg2 b86) (neg2 b317) b318 b319 b321

theorem d18108 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 4 ∨ ¬ v 94 ∨ ¬ v 101 ∨ ¬ v 85 ∨ v 331 ∨ v 283 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d18109 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 19 ∨ ¬ v 208 ∨ v 20 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b100 : ¬ v 100 := u2x1 h.g12.c1096 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b259 : v 259 := u6x2 (d9889 v h) (neg2 b79) (neg2 b73) b21 b257 b258
  have b8 : v 8 := u6x0 (d17957 v h) b136 b218 b219 (neg2 b208) (neg2 b68)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b102 : v 102 := u2x1 h.g14.c1233 (neg2 b259)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b39 : v 39 := u9x0 (d17912 v h) (neg2 b102) b361 b313 b580 (neg2 b85) b14 (neg2 b94) b579
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b34 : ¬ v 34 := u4x2 h.g5.c432 (neg2 b26) (neg2 b31) (neg2 b39)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b40 : v 40 := u8x7 (d5263 v h) (neg2 b60) b443 (neg2 b377) b444 (neg2 b102) b34 b35
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  exact u4x4 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d18110 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 580 ∨ v 364 ∨ v 316 ∨ ¬ v 19 ∨ ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 6 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inl z))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  exact u2x2 h.g35.c3114 (neg2 b582) b359

theorem d18111 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 24 ∨ ¬ v 13 ∨ v 20 ∨ v 189 ∨ v 27 ∨ ¬ v 29 ∨ v 93 ∨ v 5 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b224 : ¬ v 224 := u2x0 h.g12.c1096 (neg2 b100)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b15 : ¬ v 15 := u4x1 h.g0.c56 (neg2 b13) (neg2 b23) (neg2 b24)
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  exact u2x2 h.g10.c931 (neg2 b179) b15

theorem d18112 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 16 ∨ v 608 ∨ v 14 ∨ v 31 ∨ ¬ v 94 ∨ ¬ v 101 ∨ ¬ v 85 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b311 : ¬ v 311 := u8x0 (d18105 v h) b608 b14 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b317 : ¬ v 317 := u6x0 (d10138 v h) b16 b546 b544 b543 (neg2 b85)
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d18113 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 608 ∨ v 14 ∨ v 31 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 94 ∨ v 20 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 85 ∨ v 93 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b13 : v 13 := u10x0 (d18110 v h) b580 b364 b316 (neg2 b19) (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b6) (neg2 b58)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b79 : v 79 := u11x0 (d18111 v h) (neg2 b24) (neg2 b13) b20 b189 b27 (neg2 b29) b93 b5 (neg2 b58) (neg2 b9)
  have b30 : v 30 := u9x0 (d18112 v h) b16 b608 b14 b31 (neg2 b94) (neg2 b101) (neg2 b85) (neg2 b58)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b259 : ¬ v 259 := u2x0 h.g14.c1234 (neg2 b100)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b258 : v 258 := u6x5 (d9889 v h) (neg2 b79) (neg2 b73) b259 b21 b257
  exact u2x2 h.g14.c1232 (neg2 b258) b23

theorem d18114 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 23 ∨ v 608 ∨ v 14 ∨ ¬ v 13 ∨ v 31 ∨ ¬ v 94 ∨ v 548 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 188 ∨ ¬ v 58 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x2 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b23)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b311 : ¬ v 311 := u8x0 (d18105 v h) b608 b14 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b353 : ¬ v 353 := u5x3 (d10098 v h) b97 b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d18115 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b208 : v 208 := u8x0 (d18107 v h) b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b3 : ¬ v 3 := u10x0 (d17911 v h) (neg2 b19) (neg2 b101) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b31 : ¬ v 31 := u11x0 (d18109 v h) (neg2 b26) b3 (neg2 b19) (neg2 b208) b20 (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b13 : v 13 := u10x0 (d18110 v h) b580 b364 b316 (neg2 b19) (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b6) (neg2 b58)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b24 : ¬ v 24 := u17x0 (d18113 v h) b608 b14 b31 b21 (neg2 b19) (neg2 b94) b20 (neg2 b101) b27 (neg2 b29) (neg2 b85) b93 b5 (neg2 b6) (neg2 b58) (neg2 b9)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b11 : ¬ v 11 := u16x0 (d18114 v h) (neg2 b23) b608 b14 (neg2 b13) b31 (neg2 b94) b548 (neg2 b101) b27 (neg2 b29) (neg2 b85) (neg2 b86) b188 (neg2 b58) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b582 : v 582 := u9x0 (d17915 v h) b580 b24 b32 (neg2 b101) b27 (neg2 b94) b444 (neg2 b58)
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  exact u9x9 (d12741 v h) b61 b21 (neg2 b10) (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20

theorem d18116 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b208 : v 208 := u8x0 (d18107 v h) b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b3 : ¬ v 3 := u10x0 (d17911 v h) (neg2 b19) (neg2 b101) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b31 : ¬ v 31 := u11x0 (d18109 v h) (neg2 b26) b3 (neg2 b19) (neg2 b208) b20 (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b13 : v 13 := u10x0 (d18110 v h) b580 b364 b316 (neg2 b19) (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b6) (neg2 b58)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : ¬ v 8 := u8x0 (d18115 v h) b20 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

end Cached8101.AsymSevenEight
