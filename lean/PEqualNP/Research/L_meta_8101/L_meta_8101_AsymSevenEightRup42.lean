import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup41

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d18117 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ ¬ v 31 ∨ ¬ v 20 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b21 : ¬ v 21 := u9x5 (d17718 v h) (neg2 b20) b218 b213 b212 b217 (neg2 b58) (neg2 b10) (neg2 b9)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b548 : ¬ v 548 := u2x0 h.g32.c2760 (neg2 b79)
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b508 : v 508 := u7x2 (d17801 v h) b33 b5 b444 b21 (neg2 b58) b443
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b3 : v 3 := u6x3 (d15775 v h) b544 b12 (neg2 b85) (neg2 b58) b60
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b414 : ¬ v 414 := u15x0 (d12931 v h) b548 b612 (neg2 b102) b34 b443 b543 b547 b19 b544 b4 (neg2 b3) (neg2 b17) (neg2 b137) (neg2 b172)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b305 : ¬ v 305 := u3x1 h.g24.c2187 (neg2 b413) b12
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u3x3 h.g32.c2783 (neg2 b550) (neg2 b365) b24

theorem d18118 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u7x0 (d18116 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b243 : v 243 := u8x0 (d18117 v h) (neg2 b31) (neg2 b20) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b3 : ¬ v 3 := u10x0 (d17911 v h) (neg2 b19) (neg2 b101) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b99 : ¬ v 99 := u2x1 h.g12.c1082 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36) (neg2 b38)

theorem d18119 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 313 ∨ v 243 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b31 : ¬ v 31 := u7x0 (d18118 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b20 : v 20 := u7x0 (d18116 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b339 : v 339 := u13x1 (d18106 v h) b19 b608 b31 (neg2 b101) b27 (neg2 b86) b289 b337 b444 b607 b587 b443
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  exact u8x8 (d18091 v h) (neg2 b311) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)

theorem d18120 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 33 ∨ ¬ v 17 ∨ v 12 ∨ v 544 ∨ v 34 ∨ ¬ v 85 ∨ v 5 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b508 : v 508 := u7x2 (d17801 v h) b33 b5 b444 b21 (neg2 b58) b443
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  exact u3x3 h.g29.c2554 (neg2 b508) (neg2 b60) b34

theorem d18121 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b31 : ¬ v 31 := u7x0 (d18118 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u7x0 (d18116 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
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
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b8 : ¬ v 8 := u9x0 (d18119 v h) b313 b243 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b142 : v 142 := u6x5 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b2
  have b11 : v 11 := u2x1 h.g9.c787 (neg2 b142)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u13x0 (d18120 v h) b33 (neg2 b17) b12 b544 b34 (neg2 b85) b5 (neg2 b6) b444 (neg2 b58) b443 (neg2 b10)
  have b94 : ¬ v 94 := u11x2 (d13563 v h) b27 (neg2 b101) b337 b289 b443 b444 b336 b288 b19 (neg2 b86)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b21 : ¬ v 21 := u8x0 (d18020 v h) b94 (neg2 b20) (neg2 b29) (neg2 b137) b69 (neg2 b10) (neg2 b9)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b508 : v 508 := u7x2 (d17801 v h) b33 b5 b444 b21 (neg2 b58) b443
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b3 : v 3 := u6x3 (d15775 v h) b544 b12 (neg2 b85) (neg2 b58) b60
  have b14 : ¬ v 14 := u15x0 (d17872 v h) b292 b340 (neg2 b101) b19 (neg2 b17) (neg2 b29) (neg2 b3) (neg2 b86) b289 b337 b444 (neg2 b58) (neg2 b10) (neg2 b9)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b95 : ¬ v 95 := u9x7 (d17913 v h) b31 b584 b361 b313 (neg2 b85) b14 (neg2 b101) b583
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  exact u6x6 (d9889 v h) (neg2 b79) (neg2 b73) b259 b21 b257 b258

theorem d18122 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b13 : v 13 := u8x0 (d18121 v h) b208 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b31 : ¬ v 31 := u7x0 (d18118 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b20 : v 20 := u7x0 (d18116 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b28 : ¬ v 28 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b29)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b339 : v 339 := u13x1 (d18106 v h) b19 b608 b31 (neg2 b101) b27 (neg2 b86) b289 b337 b444 b607 b587 b443
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  exact u8x8 (d18105 v h) (neg2 b311) b608 b14 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)

theorem d18123 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b31 : ¬ v 31 := u7x0 (d18118 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u7x0 (d18116 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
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
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b13 : v 13 := u8x0 (d18121 v h) b208 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : ¬ v 8 := u8x0 (d18122 v h) b208 (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b311 : ¬ v 311 := u8x0 (d18105 v h) b608 b14 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)
  have b79 : v 79 := u6x0 (d9841 v h) (neg2 b74) b189 b188 b187 b27
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b19 : v 19 := u13x0 (d18106 v h) b339 b608 b31 (neg2 b101) b27 (neg2 b86) b289 b337 b444 b607 b587 b443
  exact u13x13 (d18120 v h) (neg2 b19) b33 (neg2 b17) b12 b544 b34 (neg2 b85) b5 (neg2 b6) b444 (neg2 b58) b443 (neg2 b10)

theorem d18124 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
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
  have b20 : v 20 := u7x0 (d18116 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b31 : ¬ v 31 := u7x0 (d18118 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b208 : v 208 := u7x0 (d18123 v h) (neg2 b101) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b19 : v 19 := u11x9 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 (neg2 b86)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b13 : v 13 := u10x0 (d18110 v h) b580 b364 b316 (neg2 b19) (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b6) (neg2 b58)
  have b26 : v 26 := u8x0 (d18108 v h) b4 (neg2 b94) (neg2 b101) (neg2 b85) b331 b283 b411
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u5x5 (d10263 v h) b317 b610 b608 (neg2 b101) b607

theorem d18125 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 219 ∨ v 214 ∨ v 212 ∨ ¬ v 29 ∨ v 217 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b29) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d18128 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 100 ∨ v 24 ∨ v 22 ∨ v 604 ∨ v 444 ∨ v 603 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b606 : ¬ v 606 := u3x0 h.g38.c3376 (neg2 b353) b22
  have b317 : ¬ v 317 := u3x1 h.g26.c2315 (neg2 b445) b24
  exact u5x5 (d10255 v h) b317 (neg2 b100) b604 b603 b606

theorem d18129 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 22 ∨ v 30 ∨ v 580 ∨ ¬ v 94 ∨ v 27 ∨ v 444 ∨ v 579 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b582 : v 582 := u6x2 (d10211 v h) b30 (neg2 b305) b579 (neg2 b94) b580
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b335 : ¬ v 335 := u3x1 h.g35.c3117 (neg2 b582) b27
  exact u4x4 (d10342 v h) b335 b445 b443 b444

theorem d18130 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 23 ∨ v 548 ∨ v 580 ∨ ¬ v 94 ∨ v 27 ∨ ¬ v 29 ∨ ¬ v 86 ∨ v 444 ∨ v 579 ∨ v 547 ∨ v 443 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x2 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b23)
  have b305 : ¬ v 305 := u9x0 (d18129 v h) b22 b30 b580 (neg2 b94) b27 b444 b579 b443
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b582 : ¬ v 582 := u3x0 h.g35.c3120 (neg2 b353) b30
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10212 v h) b27 (neg2 b287) b582 b579 (neg2 b94) b580

theorem d18132 (v : Nat → Prop) (h : Inputs v) : v 544 ∨ v 3 ∨ v 12 ∨ ¬ v 30 ∨ v 24 ∨ ¬ v 100 ∨ v 604 ∨ ¬ v 85 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b544 : ¬ v 544 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b353 : ¬ v 353 := u8x0 (d18128 v h) (neg2 b100) b24 b22 b604 b444 b603 b443
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b606 : v 606 := u6x5 (d10259 v h) b22 (neg2 b305) (neg2 b100) b604 b603
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b365 : v 365 := u2x1 h.g38.c3370 (neg2 b606)
  exact u5x5 (d10349 v h) b24 (neg2 b365) b445 b443 b444

theorem d18134 (v : Nat → Prop) (h : Inputs v) : v 335 ∨ v 21 ∨ ¬ v 8 ∨ v 20 ∨ v 61 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : ¬ v 335 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b458 : ¬ v 458 := u2x0 h.g27.c2353 b335
  have b462 : ¬ v 462 := u2x0 h.g27.c2364 b335
  exact u9x9 (d12741 v h) b61 b21 (neg2 b10) (neg2 b8) (neg2 b379) b458 b462 (neg2 b378) b20

theorem d18135 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 20 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b101 : ¬ v 101 := u6x0 (d18124 v h) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b604 : ¬ v 604 := u3x0 h.g38.c3358 (neg2 b62) b20
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b31 : ¬ v 31 := u9x0 (d18125 v h) b219 b214 b212 (neg2 b29) b217 (neg2 b58) (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b603 : ¬ v 603 := u2x0 h.g37.c3339 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b21 : ¬ v 21 := u4x2 h.g0.c52 (neg2 b9) (neg2 b13) (neg2 b23)
  have b11 : ¬ v 11 := u14x0 (d18130 v h) (neg2 b13) (neg2 b23) b548 b580 (neg2 b94) b27 (neg2 b29) (neg2 b86) b444 b579 b547 b443 (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b582 : ¬ v 582 := u3x0 h.g35.c3117 (neg2 b335) b27
  have b317 : ¬ v 317 := u6x1 (d10210 v h) b32 b582 b579 (neg2 b94) b580
  have b287 : ¬ v 287 := u6x1 (d10212 v h) b27 b582 b579 (neg2 b94) b580
  have b606 : v 606 := u5x4 (d10255 v h) b317 (neg2 b100) b604 b603
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b365 : v 365 := u2x1 h.g38.c3370 (neg2 b606)
  exact u5x5 (d10349 v h) b24 (neg2 b365) b445 b443 b444

theorem d18136 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 30 ∨ v 548 ∨ v 580 ∨ ¬ v 94 ∨ v 27 ∨ ¬ v 86 ∨ v 444 ∨ v 579 ∨ v 547 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b305 : ¬ v 305 := u9x0 (d18129 v h) b22 b30 b580 (neg2 b94) b27 b444 b579 b443
  have b550 : v 550 := u5x4 (d10143 v h) b305 (neg2 b86) b548 b547
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b445 : v 445 := u5x2 (d10347 v h) b22 (neg2 b353) b443 b444
  have b582 : ¬ v 582 := u3x0 h.g35.c3120 (neg2 b353) b30
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u6x6 (d10212 v h) b27 (neg2 b287) b582 b579 (neg2 b94) b580

theorem d18137 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 11 ∨ v 19 ∨ ¬ v 14 ∨ ¬ v 23 ∨ ¬ v 94 ∨ v 27 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 289 ∨ v 337 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b16 : ¬ v 16 := u4x1 h.g2.c196 (neg2 b14) (neg2 b23) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b15 : ¬ v 15 := u4x1 h.g0.c55 (neg2 b11) (neg2 b22) (neg2 b24)
  have b367 : ¬ v 367 := u3x0 h.g22.c1995 (neg2 b58) b15
  have b319 : ¬ v 319 := u3x0 h.g18.c1623 (neg2 b58) b15
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  exact u12x12 (d6284 v h) (neg2 b94) b292 b340 b444 b336 b288 b289 b337 (neg2 b86) b443 b19 b27

theorem d18139 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 16 ∨ v 24 ∨ ¬ v 79 ∨ v 19 ∨ v 339 ∨ v 291 ∨ ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  exact u9x9 (d10521 v h) (neg2 b79) b336 (neg2 b86) b19 b340 b292 b288 b291 b339

theorem d18140 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ ¬ v 95 ∨ v 24 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 79 ∨ ¬ v 508 ∨ v 19 ∨ v 339 ∨ v 291 ∨ ¬ v 94 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b32 : v 32 := u11x0 (d18139 v h) b16 b24 (neg2 b79) b19 b339 b291 (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b58)
  have b40 : ¬ v 40 := u4x3 h.g5.c433 (neg2 b26) (neg2 b32) (neg2 b34)
  have b66 : ¬ v 66 := u3x1 h.g29.c2559 (neg2 b508) b40
  have b321 : ¬ v 321 := u3x0 h.g18.c1641 (neg2 b95) b40
  have b369 : ¬ v 369 := u3x0 h.g22.c2013 (neg2 b95) b40
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10113 v h) b16 (neg2 b85) b367 b366 b369
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  exact u9x9 (d10521 v h) (neg2 b79) b336 (neg2 b86) b19 b340 b292 b288 b291 b339

theorem d18141 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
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
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : ¬ v 101 := u6x0 (d18124 v h) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b31 : ¬ v 31 := u9x0 (d18125 v h) b219 b214 b212 (neg2 b29) b217 (neg2 b58) (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b619 : ¬ v 619 := u2x0 h.g39.c3504 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b615 : ¬ v 615 := u2x0 h.g39.c3462 (neg2 b58)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b8 : ¬ v 8 := u7x0 (d18135 v h) b20 (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b21 : ¬ v 21 := u4x2 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b23)
  have b19 : ¬ v 19 := u4x2 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b23)
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u8x1 (d17778 v h) b93 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b17 : v 17 := u3x2 h.g7.c617 (neg2 b68) (neg2 b79)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b3 : ¬ v 3 := u4x0 h.g2.c174 (neg2 b14) (neg2 b17) (neg2 b23)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b22 : v 22 := u11x0 (d18136 v h) b30 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b24 : ¬ v 24 := u17x0 (d18137 v h) (neg2 b22) (neg2 b26) (neg2 b11) b19 (neg2 b14) (neg2 b23) (neg2 b94) b27 (neg2 b85) (neg2 b86) b289 b337 b444 (neg2 b18) (neg2 b58) b443
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b16 : v 16 := u14x0 (d18140 v h) (neg2 b95) b24 (neg2 b34) (neg2 b26) (neg2 b79) (neg2 b508) b19 b339 b291 (neg2 b94) (neg2 b85) (neg2 b86) (neg2 b58)
  have b32 : ¬ v 32 := u4x3 h.g2.c221 (neg2 b10) (neg2 b16) (neg2 b29)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b616 : ¬ v 616 := u2x0 h.g39.c3476 b66
  have b620 : ¬ v 620 := u2x0 h.g39.c3518 b66
  have b317 : ¬ v 317 := u6x2 (d10060 v h) b24 (neg2 b86) b318 b319 b321
  have b365 : ¬ v 365 := u6x2 (d10116 v h) b24 (neg2 b86) b367 b366 b369
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  exact u9x9 (d10521 v h) (neg2 b79) b336 (neg2 b86) b19 b340 b292 b288 b291 b339

theorem d18142 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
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
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b101 : ¬ v 101 := u6x0 (d18124 v h) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b31 : ¬ v 31 := u9x0 (d18125 v h) b219 b214 b212 (neg2 b29) b217 (neg2 b58) (neg2 b10) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b20 : v 20 := u6x0 (d18141 v h) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b22 : v 22 := u11x0 (d18136 v h) b30 b548 b580 (neg2 b94) b27 (neg2 b86) b444 b579 b547 b443
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  have b213 : v 213 := u6x3 (d9857 v h) (neg2 b58) (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b23 : ¬ v 23 := u14x2 (d18130 v h) (neg2 b11) (neg2 b13) b548 b580 (neg2 b94) b27 (neg2 b29) (neg2 b86) b444 b579 b547 b443 (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x2 h.g2.c182 (neg2 b6) (neg2 b8) (neg2 b20)
  have b102 : ¬ v 102 := u12x1 (d6234 v h) (neg2 b94) b289 b337 b443 (neg2 b86) b35 b336 b288 b444 b19 b27
  have b508 : v 508 := u11x3 (d13584 v h) (neg2 b377) b576 b548 b444 b443 b21 (neg2 b75) b507 b19 (neg2 b86)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d18143 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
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
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b101 : ¬ v 101 := u6x0 (d18124 v h) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u6x0 (d18141 v h) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b11 : ¬ v 11 := u6x0 (d18142 v h) (neg2 b29) b444 b69 (neg2 b10) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b179 : v 179 := u6x2 (d9833 v h) (neg2 b58) (neg2 b57) b177 b5 b178
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b19 : v 19 := u11x7 (d6446 v h) (neg2 b100) (neg2 b94) b336 b288 b289 b337 b443 (neg2 b86) b444 b27
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b14 : ¬ v 14 := u10x0 (d17908 v h) (neg2 b19) (neg2 b100) (neg2 b86) (neg2 b29) (neg2 b94) (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d18144 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ v 20 ∨ v 339 ∨ v 61 ∨ v 219 ∨ ¬ v 102 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 337 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 379 ∨ ¬ v 378 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b335 : v 335 := u8x0 (d18134 v h) b21 (neg2 b8) b20 b61 (neg2 b379) (neg2 b378) (neg2 b10)
  have b340 : ¬ v 340 := u3x0 h.g20.c1793 (neg2 b102) b35
  have b90 : v 90 := u6x0 (d10077 v h) b340 b337 (neg2 b335) b339 b336
  have b51 : v 51 := u3x2 h.g10.c904 (neg2 b172) (neg2 b90)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d18145 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 27 ∨ v 224 ∨ v 219 ∨ ¬ v 102 ∨ v 508 ∨ ¬ v 208 ∨ ¬ v 137 ∨ ¬ v 172 ∨ v 289 ∨ v 337 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 18 ∨ v 136 ∨ ¬ v 68 ∨ ¬ v 378 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b339 : ¬ v 339 := u3x0 h.g20.c1785 (neg2 b94) b27
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b19 : ¬ v 19 := u15x0 (d18144 v h) (neg2 b23) b20 b339 b61 b219 (neg2 b102) (neg2 b137) (neg2 b172) b337 (neg2 b6) (neg2 b18) (neg2 b379) (neg2 b378) (neg2 b10)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u6x6 (d17957 v h) b8 b136 b218 b219 (neg2 b208) (neg2 b68)

theorem d18146 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 27 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b29 : ¬ v 29 := u5x0 (d18143 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b20 : v 20 := u18x0 (d18145 v h) b27 b224 b219 (neg2 b102) b508 (neg2 b208) (neg2 b137) (neg2 b172) b289 b337 (neg2 b6) b444 (neg2 b18) b136 (neg2 b68) (neg2 b378) (neg2 b10)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b17 : ¬ v 17 := u9x7 (d13809 v h) (neg2 b36) b444 b63 b443 b21 (neg2 b18) (neg2 b20) (neg2 b376)
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : ¬ v 79 := u3x1 h.g7.c617 (neg2 b68) b17
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  exact u6x6 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212 b214

theorem d18147 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b29 : ¬ v 29 := u5x0 (d18143 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b87 : ¬ v 87 := u3x1 h.g10.c901 (neg2 b172) b27
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b20 : v 20 := u18x0 (d18145 v h) b27 b224 b219 (neg2 b102) b508 (neg2 b208) (neg2 b137) (neg2 b172) b289 b337 (neg2 b6) b444 (neg2 b18) b136 (neg2 b68) (neg2 b378) (neg2 b10)
  have b19 : ¬ v 19 := u6x0 (d18146 v h) b27 b444 b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u11x0 (d6446 v h) (neg2 b94) b336 b288 b289 b337 b443 b19 (neg2 b86) b444 b27
  have b21 : v 21 := u12x8 (d17899 v h) b19 b93 b63 (neg2 b86) b100 (neg2 b6) b444 (neg2 b68) (neg2 b18) (neg2 b10) (neg2 b9)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d18149 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 30 ∨ ¬ v 11 ∨ v 35 ∨ v 204 ∨ v 199 ∨ v 3 ∨ ¬ v 33 ∨ v 243 ∨ ¬ v 94 ∨ ¬ v 85 ∨ v 198 ∨ v 193 ∨ v 203 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b45 : ¬ v 45 := u8x0 (d17799 v h) (neg2 b11) b198 (neg2 b6) b79 b199 (neg2 b10) (neg2 b9)
  have b53 : ¬ v 53 := u8x0 (d17798 v h) (neg2 b11) b203 (neg2 b6) b79 b204 (neg2 b10) (neg2 b9)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b103 : ¬ v 103 := u5x0 (d10003 v h) b45 b243 b242 b241
  have b104 : ¬ v 104 := u5x0 (d10002 v h) b53 b243 b242 b241
  have b25 : ¬ v 25 := u4x0 h.g5.c425 (neg2 b30) (neg2 b33) (neg2 b38)
  have b1 : ¬ v 1 := u4x0 h.g1.c89 (neg2 b11) (neg2 b33) (neg2 b38)
  have b280 : ¬ v 280 := u2x0 h.g15.c1326 b103
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b275 : ¬ v 275 := u7x6 (d10011 v h) b3 (neg2 b85) b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10068 v h) b3 (neg2 b85) b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d18150 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b27 : v 27 := u5x0 (d18147 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b29 : ¬ v 29 := u5x0 (d18143 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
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
  have b198 : ¬ v 198 := u2x0 h.g11.c982 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b203 : ¬ v 203 := u2x0 h.g11.c996 b93
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b3 : ¬ v 3 := u16x0 (d17898 v h) (neg2 b27) b93 b217 b219 b214 (neg2 b94) b508 (neg2 b86) b243 (neg2 b6) b444 (neg2 b68) b21 (neg2 b10) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b204 : ¬ v 204 := u2x0 h.g11.c999 b100
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b64 : v 64 := u2x1 h.g31.c2718 (neg2 b544)
  have b30 : v 30 := u3x2 h.g28.c2431 (neg2 b476) (neg2 b64)
  have b79 : v 79 := u18x0 (d18149 v h) (neg2 b30) (neg2 b11) b35 b204 b199 b3 (neg2 b33) b243 (neg2 b94) (neg2 b85) b198 b193 b203 (neg2 b6) (neg2 b58) (neg2 b10) (neg2 b9)
  have b349 : ¬ v 349 := u3x0 h.g21.c1860 (neg2 b79) b21
  have b301 : ¬ v 301 := u3x0 h.g17.c1488 (neg2 b79) b21
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d18151 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b27 : v 27 := u5x0 (d18147 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b29 : ¬ v 29 := u5x0 (d18143 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b224 : ¬ v 224 := u2x0 h.g12.c1095 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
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
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b19 : ¬ v 19 := u6x0 (d18150 v h) (neg2 b23) b444 b69 (neg2 b10) (neg2 b9)
  have b21 : v 21 := u12x5 (d13453 v h) b20 b547 b508 b443 b575 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b17 : v 17 := u9x2 (d17699 v h) (neg2 b86) b20 b19 b444 (neg2 b21) (neg2 b58) b443 b59
  have b14 : ¬ v 14 := u4x1 h.g2.c192 (neg2 b10) (neg2 b21) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b39 : v 39 := u9x0 (d17912 v h) (neg2 b102) b361 b313 b580 (neg2 b85) b14 (neg2 b94) b579
  have b33 : ¬ v 33 := u4x2 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g4.c348 (neg2 b18) (neg2 b23) (neg2 b39)
  have b347 : v 347 := u7x0 (d13506 v h) b33 b63 b34 (neg2 b17) (neg2 b18) (neg2 b376)
  have b299 : v 299 := u7x0 (d13734 v h) b33 b34 b63 (neg2 b18) (neg2 b17) (neg2 b376)
  have b582 : ¬ v 582 := u3x0 h.g35.c3119 (neg2 b347) b29
  exact u6x6 (d10214 v h) (neg2 b299) b29 b582 b579 (neg2 b94) b580

theorem d18152 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b20 : v 20 := u5x0 (d18151 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b27 : v 27 := u5x0 (d18147 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b29 : ¬ v 29 := u5x0 (d18143 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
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
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b3 : ¬ v 3 := u16x0 (d17898 v h) (neg2 b27) b93 b217 b219 b214 (neg2 b94) b508 (neg2 b86) b243 (neg2 b6) b444 (neg2 b68) b21 (neg2 b10) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  exact u2x2 h.g10.c925 (neg2 b177) b11

theorem d18153 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b19 : ¬ v 19 := u5x0 (d18152 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b29 : ¬ v 29 := u5x0 (d18143 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b6 : v 6 := u5x0 (d18052 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  exact u12x12 (d17899 v h) b19 b93 b63 (neg2 b86) b100 (neg2 b6) b444 (neg2 b68) b21 (neg2 b18) (neg2 b10) (neg2 b9)

theorem d18154 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b93 : ¬ v 93 := u5x0 (d18080 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b29 : ¬ v 29 := u5x0 (d18143 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b20 : v 20 := u5x0 (d18151 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u5x0 (d18152 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b21 : v 21 := u5x0 (d18153 v h) b444 b69 (neg2 b10) (neg2 b9)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b509 : ¬ v 509 := u10x1 (d17381 v h) (neg2 b323) (neg2 b18) (neg2 b68) b8 b2 (neg2 b20) b7 (neg2 b378) b444
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b612 : v 612 := u12x3 (d12964 v h) (neg2 b378) b507 b509 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b33 : v 33 := u4x1 (d10463 v h) (neg2 b323) b509 b508
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b548 : v 548 := u10x1 (d17673 v h) b19 (neg2 b86) b7 b17 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  exact u3x3 h.g32.c2767 (neg2 b548) (neg2 b66) b24

theorem d18156 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 6 ∨ ¬ v 444 ∨ ¬ v 18 ∨ v 136 ∨ ¬ v 68 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b138 : ¬ v 138 := u2x0 h.g41.c3767 (neg2 b207)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b60 : v 60 := u5x4 (d13485 v h) (neg2 b444) b411 (neg2 b137) (neg2 b172)
  have b8 : v 8 := u5x1 (d10422 v h) (neg2 b62) b414 b413 b411
  have b21 : v 21 := u8x6 (d17929 v h) (neg2 b207) (neg2 b60) (neg2 b6) b173 (neg2 b444) (neg2 b68) (neg2 b18)
  exact u4x4 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20) (neg2 b21)

theorem d18157 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 37 ∨ v 21 ∨ ¬ v 8 ∨ ¬ v 94 ∨ ¬ v 6 ∨ ¬ v 444 ∨ ¬ v 18 ∨ v 571 ∨ ¬ v 376 ∨ v 411 ∨ v 575 ∨ ¬ v 377 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b4 : ¬ v 4 := u4x0 h.g2.c177 (neg2 b8) (neg2 b18) (neg2 b20)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b60 : v 60 := u4x3 (d13658 v h) (neg2 b444) (neg2 b138) b411
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  exact u17x17 (d17961 v h) (neg2 b138) b37 (neg2 b8) (neg2 b26) b580 b572 (neg2 b6) (neg2 b94) (neg2 b93) (neg2 b444) b571 (neg2 b376) b411 b575 (neg2 b377) b21 (neg2 b18)

theorem d18158 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 86 ∨ v 352 ∨ v 304 ∨ v 37 ∨ v 21 ∨ v 303 ∨ v 351 ∨ v 508 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d18159 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b207 : ¬ v 207 := u7x0 (d18156 v h) (neg2 b6) (neg2 b444) (neg2 b18) b136 (neg2 b68) (neg2 b10)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b138 : ¬ v 138 := u13x0 (d18157 v h) b37 b21 (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b444) (neg2 b18) b571 (neg2 b376) b411 b575 (neg2 b377)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b24 : v 24 := u8x0 (d18012 v h) b612 b37 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b81 : ¬ v 81 := u10x0 (d18158 v h) (neg2 b86) b352 b304 b37 b21 b303 b351 b508 b507
  have b264 : v 264 := u6x2 (d9893 v h) b81 (neg2 b74) b262 b29 b263
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b26 : ¬ v 26 := u4x2 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b32)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b93 : ¬ v 93 := u15x5 (d17949 v h) b26 (neg2 b137) b219 b214 (neg2 b102) b434 b433 (neg2 b86) b7 b548 (neg2 b20) (neg2 b58) (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u5x3 (d13485 v h) (neg2 b444) b411 (neg2 b137) b60
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d18160 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 6 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b207 : ¬ v 207 := u7x0 (d18156 v h) (neg2 b6) (neg2 b444) (neg2 b18) b136 (neg2 b68) (neg2 b10)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b91 : ¬ v 91 := u3x1 h.g12.c1044 (neg2 b208) b7
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b24 : v 24 := u8x0 (d18012 v h) b612 b37 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b16 : ¬ v 16 := u4x1 h.g2.c190 (neg2 b8) (neg2 b20) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b138 : ¬ v 138 := u13x0 (d18157 v h) b37 b21 (neg2 b8) (neg2 b94) (neg2 b6) (neg2 b444) (neg2 b18) b571 (neg2 b376) b411 b575 (neg2 b377)
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b86 : ¬ v 86 := u6x0 (d18159 v h) (neg2 b8) (neg2 b6) b69 (neg2 b10) (neg2 b9)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b178 : v 178 := u6x5 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b3 : ¬ v 3 := u17x0 (d17955 v h) b218 (neg2 b6) b123 b219 b327 b279 b243 b192 b172 b508 b7 (neg2 b444) b59 (neg2 b58) (neg2 b10) (neg2 b9)
  have b26 : v 26 := u13x0 (d17956 v h) b3 b218 (neg2 b6) b219 (neg2 b94) (neg2 b102) (neg2 b444) (neg2 b68) b21 (neg2 b18) b69 (neg2 b10)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  exact u8x8 (d17998 v h) b16 b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)

theorem d18161 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 86 ∨ ¬ v 6 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b207 : ¬ v 207 := u7x0 (d18156 v h) (neg2 b6) (neg2 b444) (neg2 b18) b136 (neg2 b68) (neg2 b10)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u5x0 (d18160 v h) (neg2 b6) b69 (neg2 b10) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d18162 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 6 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b207 : ¬ v 207 := u7x0 (d18156 v h) (neg2 b6) (neg2 b444) (neg2 b18) b136 (neg2 b68) (neg2 b10)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u5x0 (d18160 v h) (neg2 b6) b69 (neg2 b10) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 h.g12.c1045 (neg2 b208) b8
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b264 : v 264 := u10x1 (d18014 v h) (neg2 b87) b352 b304 b37 b303 b351 b263 b29 b507
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b329 : ¬ v 329 := u9x0 (d18051 v h) b16 b34 b612 b4 b544 (neg2 b102) (neg2 b85) b543
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u5x5 (d10422 v h) (neg2 b62) b8 b414 b413 b411

theorem d18163 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b207 : ¬ v 207 := u7x0 (d18156 v h) (neg2 b6) (neg2 b444) (neg2 b18) b136 (neg2 b68) (neg2 b10)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b8 : ¬ v 8 := u5x0 (d18160 v h) (neg2 b6) b69 (neg2 b10) (neg2 b9)
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b21 : ¬ v 21 := u5x0 (d18162 v h) (neg2 b6) b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b86 : ¬ v 86 := u6x1 (d18161 v h) b21 (neg2 b6) b69 (neg2 b10) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  exact u6x6 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b5 b178

theorem d18164 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b92 : ¬ v 92 := u5x1 (d11358 v h) b6 b2 (neg2 b61) b70
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b21 : ¬ v 21 := u4x3 h.g2.c187 (neg2 b8) (neg2 b10) (neg2 b20)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c189 (neg2 b8) (neg2 b14) (neg2 b20)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b33 : v 33 := u9x7 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 (neg2 b93)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b3 : ¬ v 3 := u4x0 h.g2.c227 (neg2 b8) (neg2 b33) (neg2 b36)
  have b86 : ¬ v 86 := u9x0 (d18032 v h) b23 b364 b316 b361 b313 b576 (neg2 b93) b575
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b29 : ¬ v 29 := u10x4 (d17811 v h) (neg2 b14) b79 b179 b189 b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b35 : v 35 := u6x4 (d9844 v h) b79 (neg2 b75) b193 b194 b192
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b101 : ¬ v 101 := u4x0 (d10462 v h) b29 b243 b242
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  exact u6x6 (d9857 v h) (neg2 b58) (neg2 b57) b7 b213 b212 b214

theorem d18165 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 86 ∨ ¬ v 29 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b177 : v 177 := u6x3 (d9833 v h) (neg2 b58) (neg2 b57) b179 b5 b178
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b26) (neg2 b29)
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b281 : ¬ v 281 := u3x1 h.g29.c2562 (neg2 b509) b34
  have b550 : v 550 := u6x5 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  exact u3x3 h.g25.c2195 (neg2 b414) (neg2 b353) b12

theorem d18166 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b94 : v 94 := u8x1 (d18020 v h) (neg2 b21) (neg2 b20) (neg2 b29) (neg2 b137) b69 (neg2 b10) (neg2 b9)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b101 : ¬ v 101 := u8x3 (d18108 v h) b26 b4 (neg2 b94) (neg2 b85) b331 b283 b411
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b208 : v 208 := u4x1 (d10309 v h) b101 b207 b206
  have b14 : ¬ v 14 := u8x1 (d14926 v h) (neg2 b9) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476) b212
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d18167 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b21 : ¬ v 21 := u5x0 (d18166 v h) (neg2 b29) b69 (neg2 b10) (neg2 b9)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b86 : ¬ v 86 := u6x1 (d18165 v h) b21 (neg2 b29) b69 (neg2 b10) (neg2 b9)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b14 : ¬ v 14 := u10x0 (d17811 v h) b79 b179 b189 (neg2 b29) b187 b177 (neg2 b58) (neg2 b10) (neg2 b9)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  exact u2x2 h.g11.c942 (neg2 b183) b14

theorem d18168 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 612 ∨ ¬ v 26 ∨ ¬ v 87 ∨ ¬ v 94 ∨ v 29 ∨ v 262 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b365 : ¬ v 365 := u7x0 (d18018 v h) b32 b40 b580 (neg2 b94) b29 (neg2 b58)
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  exact u6x6 (d10058 v h) b32 (neg2 b87) (neg2 b317) b318 b319 b321

theorem d18169 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 21 ∨ ¬ v 86 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b33 : v 33 := u9x7 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 (neg2 b93)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b92 : ¬ v 92 := u5x1 (d11358 v h) b6 b2 (neg2 b61) b70
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b212 : v 212 := u14x0 (d18079 v h) (neg2 b14) (neg2 b85) b158 b214 b544 b34 b243 (neg2 b20) (neg2 b93) b5 (neg2 b58) (neg2 b10) (neg2 b9)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b11 : v 11 := u2x1 h.g12.c1063 (neg2 b212)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b24 : ¬ v 24 := u10x0 (d18168 v h) b612 (neg2 b26) (neg2 b87) (neg2 b94) b29 b262 (neg2 b20) (neg2 b18) (neg2 b58)
  have b37 : v 37 := u8x2 (d18012 v h) b24 b612 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b23 : v 23 := u8x0 (d10548 v h) b24 (neg2 b444) b547 (neg2 b86) (neg2 b93) b19 (neg2 b102)
  have b7 : ¬ v 7 := u4x0 h.g1.c103 (neg2 b9) (neg2 b36) (neg2 b37)
  have b3 : ¬ v 3 := u4x0 h.g2.c228 (neg2 b10) (neg2 b33) (neg2 b37)
  have b4 : ¬ v 4 := u4x0 h.g2.c180 (neg2 b14) (neg2 b18) (neg2 b23)
  have b78 : v 78 := u19x3 (d17952 v h) b8 (neg2 b208) (neg2 b85) b5 (neg2 b93) (neg2 b86) b29 b508 b7 b34 b576 b548 (neg2 b20) (neg2 b58) b21 b4 (neg2 b10) (neg2 b9)
  exact u3x3 h.g7.c616 (neg2 b68) (neg2 b78) b3

theorem d18170 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 5 ∨ v 433 ∨ v 434 ∨ v 21 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b92 : ¬ v 92 := u5x1 (d11358 v h) b6 b2 (neg2 b61) b70
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b7 : v 7 := u11x6 (d17941 v h) b26 b136 (neg2 b94) b6 b214 b184 b79 (neg2 b58) (neg2 b10) (neg2 b9)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b24 : v 24 := u8x0 (d18012 v h) b612 b37 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b144 : v 144 := u6x2 (d9809 v h) (neg2 b58) (neg2 b57) b143 b2 b142
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  exact u2x2 h.g9.c793 (neg2 b144) b15

theorem d18171 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 612 ∨ ¬ v 11 ∨ ¬ v 26 ∨ v 213 ∨ ¬ v 94 ∨ v 29 ∨ v 262 ∨ v 158 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b87 : ¬ v 87 := u10x3 (d18168 v h) (neg2 b24) b612 (neg2 b26) (neg2 b94) b29 b262 (neg2 b20) (neg2 b18) (neg2 b58)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b157 : v 157 := u6x4 (d9821 v h) (neg2 b81) (neg2 b75) b158 b159 b34
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d18172 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 26 ∨ v 433 ∨ v 434 ∨ v 21 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b433 : ¬ v 433 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b434 : ¬ v 434 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b92 : ¬ v 92 := u5x1 (d11358 v h) b6 b2 (neg2 b61) b70
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b60 : v 60 := u5x0 (d9916 v h) (neg2 b380) b12 b434 b433
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b24 : ¬ v 24 := u12x0 (d18171 v h) b612 (neg2 b11) (neg2 b26) b213 (neg2 b94) b29 b262 b158 (neg2 b20) (neg2 b18) (neg2 b58)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b37 : v 37 := u8x2 (d18012 v h) b24 b612 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b38 : ¬ v 38 := u4x3 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b37)
  have b157 : v 157 := u6x4 (d9821 v h) (neg2 b81) (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d18173 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 86 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b92 : ¬ v 92 := u5x1 (d11358 v h) b6 b2 (neg2 b61) b70
  have b143 : ¬ v 143 := u2x0 h.g9.c788 b92
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b5 : v 5 := u6x0 (d18169 v h) b21 (neg2 b86) b69 (neg2 b10) (neg2 b9)
  have b26 : v 26 := u8x0 (d18170 v h) (neg2 b5) b433 b434 b21 b69 (neg2 b10) (neg2 b9)
  have b11 : ¬ v 11 := u8x0 (d18172 v h) (neg2 b26) b433 b434 b21 b69 (neg2 b10) (neg2 b9)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b212 : ¬ v 212 := u2x0 h.g12.c1063 b11
  have b144 : v 144 := u6x2 (d9809 v h) (neg2 b58) (neg2 b57) b143 b2 b142
  have b7 : v 7 := u6x2 (d9857 v h) (neg2 b58) (neg2 b57) b213 b212 b214
  have b15 : v 15 := u2x1 h.g9.c793 (neg2 b144)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b24 : ¬ v 24 := u4x3 h.g0.c50 (neg2 b7) (neg2 b15) (neg2 b20)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  exact u8x8 (d18012 v h) b24 b612 b37 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)

theorem d18174 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b303 : ¬ v 303 := u3x0 h.g17.c1503 (neg2 b94) b29
  have b351 : ¬ v 351 := u3x0 h.g21.c1875 (neg2 b94) b29
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b21 : v 21 := u5x0 (d18173 v h) (neg2 b86) b69 (neg2 b10) (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b23 : ¬ v 23 := u4x3 h.g2.c192 (neg2 b10) (neg2 b14) (neg2 b21)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b264 : v 264 := u10x1 (d18014 v h) (neg2 b87) b352 b304 b37 b303 b351 b263 b29 b507
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b32 : v 32 := u2x1 h.g14.c1249 (neg2 b264)
  have b19 : ¬ v 19 := u4x1 h.g3.c316 (neg2 b18) (neg2 b26) (neg2 b27)
  have b24 : ¬ v 24 := u4x1 h.g3.c321 (neg2 b18) (neg2 b26) (neg2 b32)
  exact u8x8 (d10548 v h) b23 b24 (neg2 b444) b547 (neg2 b86) (neg2 b93) b19 (neg2 b102)

theorem d18175 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 21 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b86 : ¬ v 86 := u4x0 (d18174 v h) b69 (neg2 b10) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b576 : ¬ v 576 := u2x0 (d17534 v h) (neg2 b444)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b33 : v 33 := u9x7 (d14471 v h) b13 b576 (neg2 b381) b508 b21 b575 b59 (neg2 b93)
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b548 : ¬ v 548 := u2x0 (d17491 v h) (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b17 : ¬ v 17 := u9x5 (d16563 v h) (neg2 b36) b21 b63 b576 b548 (neg2 b20) (neg2 b68) (neg2 b18)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b7 : v 7 := u11x6 (d17941 v h) b26 b136 (neg2 b94) b6 b214 b184 b79 (neg2 b58) (neg2 b10) (neg2 b9)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b578 : ¬ v 578 := u3x0 h.g35.c3078 (neg2 b347) b21
  have b275 : ¬ v 275 := u6x1 (d17572 v h) (neg2 b347) (neg2 b68) b17 b21 (neg2 b444)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b3 : ¬ v 3 := u4x0 h.g2.c230 (neg2 b14) (neg2 b33) (neg2 b39)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  exact u10x10 (d16050 v h) b323 (neg2 b444) b578 b550 b17 b385 (neg2 b68) (neg2 b376) (neg2 b18) b69

theorem d18176 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 94 ∨ v 29 ∨ v 8 ∨ v 262 ∨ ¬ v 85 ∨ v 544 ∨ ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b264 : ¬ v 264 := u2x0 h.g14.c1249 b32
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b321 : ¬ v 321 := u3x0 h.g18.c1640 (neg2 b94) b32
  have b369 : ¬ v 369 := u3x0 h.g22.c2012 (neg2 b94) b32
  have b365 : ¬ v 365 := u7x0 (d18018 v h) b32 b40 b580 (neg2 b94) b29 (neg2 b58)
  have b81 : v 81 := u6x0 (d9893 v h) (neg2 b74) b264 b262 b29 b263
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b367 : ¬ v 367 := u3x0 h.g22.c1999 (neg2 b81) b40
  have b319 : ¬ v 319 := u3x0 h.g18.c1627 (neg2 b81) b40
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b16 : v 16 := u8x0 (d17998 v h) b612 b369 b321 b319 b367 (neg2 b102) (neg2 b85)
  have b509 : ¬ v 509 := u3x0 h.g29.c2567 (neg2 b317) b40
  have b4 : ¬ v 4 := u4x0 h.g2.c181 (neg2 b16) (neg2 b18) (neg2 b24)
  exact u12x12 (d12964 v h) (neg2 b378) b507 b509 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)

theorem d18177 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b86 : ¬ v 86 := u4x0 (d18174 v h) b69 (neg2 b10) (neg2 b9)
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : v 5 := u6x4 (d9833 v h) (neg2 b58) (neg2 b57) b179 b177 b178
  have b26 : v 26 := u5x0 (d18175 v h) b21 b69 (neg2 b10) (neg2 b9)
  have b24 : ¬ v 24 := u12x0 (d18176 v h) (neg2 b26) (neg2 b94) b29 b8 b262 (neg2 b85) b544 (neg2 b20) (neg2 b18) (neg2 b58) (neg2 b378)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b37 : v 37 := u8x2 (d18012 v h) b24 b612 b21 (neg2 b102) b508 (neg2 b444) (neg2 b68)
  have b39 : ¬ v 39 := u4x3 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b37)
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  exact u6x6 (d9844 v h) b79 (neg2 b75) b193 b194 b35 b192

theorem d18178 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u3x0 (d17964 v h) (neg2 b10) (neg2 b9)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b2 : ¬ v 2 := u5x1 (d17963 v h) (neg2 b68) b69 (neg2 b10) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b18 : v 18 := u4x0 (d18019 v h) b69 (neg2 b10) (neg2 b9)
  have b444 : v 444 := u4x0 (d18154 v h) b69 (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b6 : ¬ v 6 := u4x0 (d18163 v h) b69 (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b137 : v 137 := u4x1 (d10387 v h) (neg2 b68) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b8 : ¬ v 8 := u4x0 (d18164 v h) b69 (neg2 b10) (neg2 b9)
  have b29 : ¬ v 29 := u4x0 (d18167 v h) b69 (neg2 b10) (neg2 b9)
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b208 : v 208 := u4x0 (d16465 v h) b207 b29 (neg2 b75)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d17957 v h) b8 b136 b219 (neg2 b208) (neg2 b68)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b21 : v 21 := u4x0 (d18177 v h) b69 (neg2 b10) (neg2 b9)
  have b4 : ¬ v 4 := u4x0 h.g2.c178 (neg2 b10) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b212 : v 212 := u8x7 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b21) (neg2 b20) (neg2 b476)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b26 : v 26 := u3x2 h.g8.c763 (neg2 b137) (neg2 b87)
  have b24 : ¬ v 24 := u12x0 (d18176 v h) (neg2 b26) (neg2 b94) b29 b8 b262 (neg2 b85) b544 (neg2 b20) (neg2 b18) (neg2 b58) (neg2 b378)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b281 : ¬ v 281 := u7x0 (d12167 v h) b37 b34 b507 (neg2 b102) b508 b612
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  have b329 : ¬ v 329 := u3x1 h.g39.c3454 (neg2 b614) b34
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d18182 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 26 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 101 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  exact u10x10 (d14117 v h) b26 b331 b283 b2 b333 b285 b411 (neg2 b101) (neg2 b62) (neg2 b69)

theorem d18183 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 13 ∨ v 27 ∨ v 20 ∨ ¬ v 79 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 69 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b608 : v 608 := u10x2 (d18055 v h) b23 b31 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b87 : ¬ v 87 := u8x4 (d17986 v h) b23 b364 b316 b31 (neg2 b79) (neg2 b93) b575
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b7 : ¬ v 7 := u4x0 h.g0.c75 (neg2 b9) (neg2 b28) (neg2 b29)
  exact u10x10 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212

theorem d18184 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 13 ∨ v 27 ∨ v 5 ∨ v 20 ∨ ¬ v 79 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 69 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : ¬ v 2 := u10x0 (d18183 v h) (neg2 b18) (neg2 b13) b27 b20 (neg2 b79) (neg2 b58) b444 (neg2 b69) (neg2 b9)
  have b138 : v 138 := u3x1 (d11352 v h) (neg2 b69) b2
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  exact u10x10 (d14193 v h) b27 (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)

theorem d18185 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 58 ∨ v 208 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  exact u8x8 (d14259 v h) (neg2 b101) b1 (neg2 b58) b25 b327 b279 (neg2 b62) (neg2 b84)

theorem d18186 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b3 : ¬ v 3 := u5x0 (d18185 v h) (neg2 b58) b208 (neg2 b10) (neg2 b9)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b18 : v 18 := u6x2 (d15831 v h) b17 (neg2 b58) b3 b444 b60
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b6 : v 6 := u2x1 (d17942 v h) (neg2 b138)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  exact u10x10 (d14193 v h) b27 (neg2 b58) (neg2 b101) b444 b443 b339 b291 (neg2 b62) b5 (neg2 b84)

theorem d18187 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b539 : ¬ v 539 := u3x0 h.g30.c2672 (neg2 b377) b5
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b58 : ¬ v 58 := u4x0 (d18186 v h) b444 (neg2 b10) (neg2 b9)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b98 : ¬ v 98 := u5x0 (d10323 v h) b7 b208 b207 b206
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b114 : ¬ v 114 := u2x0 h.g7.c667 b98
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b2 : ¬ v 2 := u4x0 h.g0.c41 (neg2 b15) (neg2 b18) (neg2 b24)
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b11 : ¬ v 11 := u4x0 h.g0.c55 (neg2 b15) (neg2 b22) (neg2 b24)
  have b411 : ¬ v 411 := u3x0 h.g24.c2172 (neg2 b382) b16
  have b3 : v 3 := u7x1 (d13696 v h) b11 b2 b540 b373 b539 (neg2 b69)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b59 : v 59 := u7x3 (d14106 v h) b1 b2 b540 b411 b539 (neg2 b69)
  exact u3x3 h.g27.c2427 (neg2 b476) (neg2 b59) b25

theorem d18188 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 179 ∨ v 27 ∨ v 5 ∨ v 208 ∨ ¬ v 69 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d18190 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 552 ∨ v 8 ∨ ¬ v 24 ∨ ¬ v 79 ∨ v 218 ∨ ¬ v 6 ∨ ¬ v 101 ∨ ¬ v 29 ∨ ¬ v 93 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b551 : ¬ v 551 := u3x0 h.g32.c2795 (neg2 b377) b27
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b30 : ¬ v 30 := u4x3 h.g2.c219 (neg2 b10) (neg2 b12) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b355 : ¬ v 355 := u3x0 h.g21.c1905 (neg2 b79) b22
  have b307 : ¬ v 307 := u3x0 h.g17.c1533 (neg2 b79) b22
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b554 : v 554 := u5x1 (d10151 v h) b305 b552 b551 (neg2 b87)
  exact u2x2 h.g32.c2817 (neg2 b554) b353

theorem d18191 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 79 ∨ v 292 ∨ v 340 ∨ v 5 ∨ v 444 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u11x11 (d14112 v h) (neg2 b79) b340 b292 b339 b291 b19 b443 b444 (neg2 b62) b5 (neg2 b84)

theorem d18192 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 79 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b19 : v 19 := u7x0 (d18191 v h) (neg2 b79) b292 b340 b5 b444 (neg2 b69)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b7 : v 7 := u7x0 (d18187 v h) (neg2 b24) (neg2 b18) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b552 : v 552 := u11x1 (d18190 v h) (neg2 b19) b8 (neg2 b24) (neg2 b79) b218 (neg2 b6) (neg2 b101) (neg2 b29) (neg2 b93) (neg2 b10)
  exact u3x3 h.g32.c2805 (neg2 b552) (neg2 b62) b28

theorem d18193 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 19 ∨ ¬ v 79 ∨ v 20 ∨ v 108 ∨ ¬ v 6 ∨ v 58 ∨ ¬ v 102 ∨ ¬ v 29 ∨ ¬ v 69 ∨ ¬ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b32 : v 32 := u7x3 (d18035 v h) b24 b319 b367 b20 (neg2 b102) (neg2 b93)
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b16 : ¬ v 16 := u4x1 h.g2.c221 (neg2 b10) (neg2 b29) (neg2 b32)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b3 : ¬ v 3 := u4x0 h.g2.c200 (neg2 b10) (neg2 b25) (neg2 b29)
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d18194 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b58 : ¬ v 58 := u4x0 (d18186 v h) b444 (neg2 b10) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b100 : ¬ v 100 := u3x2 (d9050 v h) (neg2 b173) b20
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b19 : v 19 := u7x0 (d18191 v h) (neg2 b79) b292 b340 b5 b444 (neg2 b69)
  have b24 : v 24 := u11x0 (d18193 v h) (neg2 b19) (neg2 b79) b20 b108 (neg2 b6) b58 (neg2 b102) (neg2 b29) (neg2 b69) (neg2 b10)
  have b18 : ¬ v 18 := u7x1 (d18192 v h) (neg2 b24) (neg2 b79) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  exact u10x10 (d17810 v h) (neg2 b79) b60 b334 b286 b333 b285 (neg2 b85) b411 b18 b4

theorem d18195 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b20 : v 20 := u5x0 (d18194 v h) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b79 : ¬ v 79 := u7x2 (d18192 v h) (neg2 b24) (neg2 b18) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b7 : v 7 := u7x0 (d18187 v h) (neg2 b24) (neg2 b18) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b179 : v 179 := u7x1 (d18188 v h) b79 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  exact u2x2 h.g10.c931 (neg2 b179) b15

theorem d18196 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b366 : ¬ v 366 := u1x0 (d17302 v h) 
  have b318 : ¬ v 318 := u1x0 (d17292 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b58 : ¬ v 58 := u4x0 (d18186 v h) b444 (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b24 : ¬ v 24 := u6x0 (d18195 v h) (neg2 b18) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b20 : v 20 := u5x0 (d18194 v h) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u5x0 (d12066 v h) (neg2 b173) b206 b208 b207
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  have b19 : v 19 := u7x0 (d18191 v h) (neg2 b79) b292 b340 b5 b444 (neg2 b69)
  have b367 : ¬ v 367 := u3x0 h.g22.c1997 (neg2 b79) b24
  have b319 : ¬ v 319 := u3x0 h.g18.c1625 (neg2 b79) b24
  have b21 : ¬ v 21 := u4x3 h.g2.c183 (neg2 b6) (neg2 b10) (neg2 b19)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b257 : v 257 := u6x4 (d9889 v h) (neg2 b79) (neg2 b73) b259 b21 b258
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b508 : v 508 := u11x2 (d14377 v h) (neg2 b79) (neg2 b19) b575 b21 b34 b507 (neg2 b138) b411 (neg2 b6) (neg2 b69)
  have b365 : ¬ v 365 := u6x2 (d10115 v h) b15 (neg2 b84) b367 b366 b369
  have b317 : ¬ v 317 := u6x2 (d10059 v h) b15 (neg2 b84) b318 b319 b321
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  exact u4x4 (d10271 v h) b317 b614 b612 (neg2 b102)

theorem d18197 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 6 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b20 : v 20 := u5x0 (d18194 v h) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b58 : ¬ v 58 := u4x0 (d18186 v h) b444 (neg2 b10) (neg2 b9)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b113 : ¬ v 113 := u2x0 h.g7.c665 (neg2 b93)
  have b24 : ¬ v 24 := u6x0 (d18195 v h) (neg2 b18) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b114 : ¬ v 114 := u2x0 h.g7.c669 b24
  have b112 : v 112 := u6x5 (d9788 v h) b58 (neg2 b73) b114 b113 b17
  have b22 : v 22 := u2x1 h.g7.c663 (neg2 b112)
  have b79 : ¬ v 79 := u6x0 (d18196 v h) (neg2 b18) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b179 : v 179 := u7x1 (d18188 v h) b79 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b8 : ¬ v 8 := u4x0 h.g2.c187 (neg2 b10) (neg2 b20) (neg2 b21)
  have b12 : ¬ v 12 := u4x1 h.g2.c191 (neg2 b10) (neg2 b21) (neg2 b22)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d18198 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b20 : v 20 := u5x0 (d18194 v h) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b18 : ¬ v 18 := u5x0 (d18197 v h) (neg2 b6) b444 (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x1 (d9644 v h) b18
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b15 : ¬ v 15 := u4x1 h.g0.c25 (neg2 b9) (neg2 b10) (neg2 b16)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b79 : v 79 := u7x0 (d18188 v h) b179 b27 b5 b208 (neg2 b69) (neg2 b9)
  have b411 : ¬ v 411 := u2x0 h.g24.c2161 (neg2 b79)
  exact u10x10 (d17810 v h) (neg2 b79) b60 b334 b286 b333 b285 (neg2 b85) b411 b18 b4

theorem d18199 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 373 ∨ v 280 ∨ v 328 ∨ ¬ v 2 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b277 : ¬ v 277 := u3x0 h.g15.c1308 (neg2 b79) b17
  have b325 : ¬ v 325 := u3x0 h.g19.c1680 (neg2 b79) b17
  have b275 : ¬ v 275 := u8x0 (d12104 v h) (neg2 b2) (neg2 b137) b279 (neg2 b69) b280 b276 b277
  have b323 : ¬ v 323 := u7x0 (d12103 v h) (neg2 b137) b327 (neg2 b69) b328 b324 b325
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u4x4 (d10299 v h) (neg2 b79) b374 b375 b373

theorem d18200 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b6 : ¬ v 6 := u4x0 (d18198 v h) b444 (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u7x0 (d18199 v h) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b575 : ¬ v 575 := u2x0 (d8423 v h) b17
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b13 : ¬ v 13 := u13x0 (d17866 v h) (neg2 b85) (neg2 b101) (neg2 b29) (neg2 b93) b182 b184 b6 b575 (neg2 b18) (neg2 b2) (neg2 b10) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  exact u2x2 h.g11.c956 (neg2 b188) b31

theorem d18201 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 118 ∨ v 25 ∨ v 58 ∨ v 243 ∨ ¬ v 29 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b179 : v 179 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  exact u8x8 (d14973 v h) b98 b58 (neg2 b29) b118 (neg2 b21) b25 (neg2 b62) (neg2 b69)

theorem d18202 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 78 ∨ v 18 ∨ v 26 ∨ v 153 ∨ v 243 ∨ ¬ v 29 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b100 : v 100 := u2x1 h.g11.c943 (neg2 b184)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  exact u10x10 (d13384 v h) b99 b78 b18 b26 (neg2 b21) b148 (neg2 b29) b153 (neg2 b74) (neg2 b73)

theorem d18203 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b443 : ¬ v 443 := u2x1 (d8425 v h) b17
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b208 : ¬ v 208 := u5x2 (d7213 v h) (neg2 b476) b443 b444 (neg2 b173)
  have b29 : v 29 := u3x1 (d14252 v h) b208 (neg2 b69)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b58 : ¬ v 58 := u4x0 (d18186 v h) b444 (neg2 b10) (neg2 b9)
  have b6 : ¬ v 6 := u4x0 (d18198 v h) b444 (neg2 b10) (neg2 b9)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b59 : ¬ v 59 := u3x1 h.g27.c2427 (neg2 b476) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b79 : ¬ v 79 := u7x0 (d18199 v h) b373 b280 b328 (neg2 b2) (neg2 b137) (neg2 b69)
  have b18 : ¬ v 18 := u4x0 (d18200 v h) b444 (neg2 b10) (neg2 b9)
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b184 : ¬ v 184 := u8x0 (d18202 v h) b78 b18 b26 b153 b243 (neg2 b29) b148
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b118 : ¬ v 118 := u2x0 h.g8.c680 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b179 : ¬ v 179 := u7x0 (d18201 v h) b118 b25 b58 b243 (neg2 b29) (neg2 b69)
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d18204 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 218 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b138 : ¬ v 138 := u4x1 (d13658 v h) (neg2 b444) b411 b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  exact u17x17 (d17955 v h) (neg2 b3) b218 (neg2 b6) b123 b219 b327 b279 b243 b192 b172 b508 b7 (neg2 b444) b59 (neg2 b58) (neg2 b10) (neg2 b9)

theorem d18205 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 14 ∨ ¬ v 18 ∨ ¬ v 94 ∨ ¬ v 444 ∨ v 60 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b411 : v 411 := u4x2 (d13658 v h) (neg2 b444) (neg2 b138) b60
  have b26 : v 26 := u3x2 h.g9.c770 (neg2 b138) (neg2 b94)
  have b381 : ¬ v 381 := u3x1 h.g24.c2171 (neg2 b411) b14
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b23 : v 23 := u3x2 h.g26.c2306 (neg2 b444) (neg2 b65)
  exact u4x4 h.g3.c320 (neg2 b18) (neg2 b23) (neg2 b26) (neg2 b31)

theorem d18206 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b60 : ¬ v 60 := u2x0 (d13455 v h) (neg2 b69)
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b63 : ¬ v 63 := u3x1 h.g27.c2430 (neg2 b476) b29
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b59 : ¬ v 59 := u3x1 h.g26.c2301 (neg2 b444) b17
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b58 : ¬ v 58 := u6x0 (d18204 v h) b218 (neg2 b18) (neg2 b6) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u6x0 (d18205 v h) b14 (neg2 b18) (neg2 b94) (neg2 b444) b60
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b65 : ¬ v 65 := u3x1 h.g26.c2306 (neg2 b444) b23
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b381 : v 381 := u2x0 h.g33.c2950 b65
  have b37 : ¬ v 37 := u4x3 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b411 : ¬ v 411 := u3x0 h.g24.c2171 (neg2 b381) b14
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b114 : v 114 := u9x2 (d15098 v h) b58 b123 b124 (neg2 b36) (neg2 b20) (neg2 b62) b33 (neg2 b69)
  have b347 : v 347 := u9x2 (d13822 v h) b508 b612 b37 b34 (neg2 b102) b411 b507 b60
  have b24 : v 24 := u2x1 h.g7.c669 (neg2 b114)
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  exact u13x13 (d12257 v h) b614 b15 b40 (neg2 b24) b411 b373 (neg2 b62) b33 b612 b508 b34 (neg2 b20) (neg2 b102)

theorem d18207 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b5 : ¬ v 5 := u4x0 h.g0.c15 (neg2 b9) (neg2 b6) (neg2 b10)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  exact u5x5 (d10006 v h) (neg2 b100) b21 b243 b242 b241

theorem d18208 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b29 : ¬ v 29 := u4x3 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b13 : v 13 := u4x0 (d18207 v h) (neg2 b6) (neg2 b10) (neg2 b9)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  have b18 : ¬ v 18 := u5x1 (d18206 v h) (neg2 b13) (neg2 b6) (neg2 b10) (neg2 b9)
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b137 : v 137 := u4x2 (d10470 v h) (neg2 b73) b18 b136
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  exact u4x4 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d18209 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b6 : ¬ v 6 := u3x0 (d18208 v h) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b136 : ¬ v 136 := u2x1 h.g40.c3558 (neg2 b69)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  exact u10x10 (d5437 v h) b136 b29 (neg2 b2) b213 b1 b4 b6 b7 (neg2 b9) (neg2 b5)

theorem d18210 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 29 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b6 : ¬ v 6 := u3x0 (d18208 v h) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b18 : ¬ v 18 := u3x0 (d18209 v h) (neg2 b10) (neg2 b9)
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b58 : ¬ v 58 := u5x1 (d18185 v h) (neg2 b3) b208 (neg2 b10) (neg2 b9)
  have b78 : ¬ v 78 := u9x1 (d14246 v h) (neg2 b101) b26 b4 (neg2 b85) b333 b285 b330 b282
  have b179 : ¬ v 179 := u7x0 (d18201 v h) b118 b25 b58 b243 (neg2 b29) (neg2 b69)
  have b184 : ¬ v 184 := u8x0 (d18202 v h) b78 b18 b26 b153 b243 (neg2 b29) b148
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d18211 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 26 ∨ ¬ v 29 ∨ v 8 ∨ v 18 ∨ v 4 ∨ ¬ v 85 ∨ v 153 ∨ v 6 ∨ ¬ v 444 ∨ v 182 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b333 : ¬ v 333 := u3x0 h.g19.c1739 (neg2 b93) b18
  have b285 : ¬ v 285 := u3x0 h.g15.c1367 (neg2 b93) b18
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b148 : ¬ v 148 := u2x0 h.g9.c803 (neg2 b93)
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b21 : ¬ v 21 := u15x4 (d14426 v h) b14 b26 b4 (neg2 b29) b333 b285 b18 b80 (neg2 b444) b8 (neg2 b85) b153 b6 b148
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  exact u2x2 h.g11.c943 (neg2 b184) b100

theorem d18212 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b6 : ¬ v 6 := u3x0 (d18208 v h) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b18 : ¬ v 18 := u3x0 (d18209 v h) (neg2 b10) (neg2 b9)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b1 : ¬ v 1 := u4x0 h.g0.c4 (neg2 b9) (neg2 b3) (neg2 b10)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b4 : ¬ v 4 := u4x2 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b10)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b27 : v 27 := u3x2 h.g27.c2429 (neg2 b476) (neg2 b61)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b182 : ¬ v 182 := u2x0 h.g10.c937 b86
  have b173 : v 173 := u2x0 (d13597 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b208 : v 208 := u4x0 (d18210 v h) (neg2 b29) (neg2 b10) (neg2 b9)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b14 : v 14 := u12x0 (d18211 v h) b26 (neg2 b29) b8 b18 b4 (neg2 b85) b153 b6 (neg2 b444) b182 (neg2 b93)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b31 : ¬ v 31 := u4x3 h.g2.c220 (neg2 b10) (neg2 b14) (neg2 b29)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b7 : v 7 := u8x1 (d7648 v h) b580 (neg2 b84) b25 b31 b13 (neg2 b94) b1
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b243 : ¬ v 243 := u3x0 h.g13.c1184 (neg2 b93) b21
  exact u5x5 (d10006 v h) (neg2 b100) b21 b243 b242 b241

theorem d18213 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b69 : v 69 := u3x0 (d18178 v h) (neg2 b10) (neg2 b9)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b17 : ¬ v 17 := u2x0 (d14891 v h) (neg2 b69)
  have b86 : ¬ v 86 := u3x1 h.g7.c624 (neg2 b69) b17
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b444 : v 444 := u3x0 (d18203 v h) (neg2 b10) (neg2 b9)
  have b79 : ¬ v 79 := u2x1 h.g26.c2300 (neg2 b444)
  have b20 : v 20 := u3x2 h.g26.c2303 (neg2 b444) (neg2 b62)
  have b6 : ¬ v 6 := u3x0 (d18208 v h) (neg2 b10) (neg2 b9)
  have b138 : ¬ v 138 := u2x0 (d17942 v h) b6
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b18 : ¬ v 18 := u3x0 (d18209 v h) (neg2 b10) (neg2 b9)
  have b33 : v 33 := u5x2 (d15111 v h) (neg2 b20) (neg2 b476) b18 (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b33) (neg2 b36)
  have b29 : ¬ v 29 := u3x0 (d18212 v h) (neg2 b10) (neg2 b9)
  have b208 : v 208 := u3x0 (d14252 v h) b29 (neg2 b69)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b243 : ¬ v 243 := u3x0 h.g13.c1185 (neg2 b94) b29
  have b101 : ¬ v 101 := u4x1 (d14810 v h) b29 (neg2 b94) b242
  have b214 : ¬ v 214 := u2x0 h.g12.c1067 b101
  have b219 : ¬ v 219 := u2x0 h.g12.c1081 b101
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c24 (neg2 b9) (neg2 b10) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b33)
  have b21 : ¬ v 21 := u8x4 (d14926 v h) (neg2 b9) (neg2 b14) b214 (neg2 b10) (neg2 b20) (neg2 b476) b212
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b35 : v 35 := u5x0 (d8224 v h) b193 b172 b192 (neg2 b444)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  exact u6x6 (d9832 v h) b79 (neg2 b57) b179 b177 b5 b178

theorem d18214 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 142 ∨ v 143 ∨ v 144 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inl z))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u2x0 (d17383 v h) b2
  have b58 : ¬ v 58 := u6x0 (d9809 v h) (neg2 b57) b144 b143 b2 b142
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  exact u2x2 h.g7.c614 (neg2 b68) b58

theorem d18215 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 35 ∨ v 254 ∨ ¬ v 58 ∨ v 21 ∨ v 443 ∨ v 60 ∨ ¬ v 2 ∨ v 253 ∨ v 94 ∨ v 27 ∨ v 222 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 507 ∨ v 20 ∨ v 5 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : ¬ v 87 := u10x2 (d14136 v h) (neg2 b58) b27 b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b7 : v 7 := u10x1 (d13556 v h) b94 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  exact u10x10 (d14382 v h) b612 b37 b508 b21 (neg2 b102) b34 b507 (neg2 b138) b411 b60

theorem d18216 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 58 ∨ v 21 ∨ v 443 ∨ v 60 ∨ ¬ v 2 ∨ v 137 ∨ v 253 ∨ ¬ v 93 ∨ v 94 ∨ v 27 ∨ ¬ v 177 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 507 ∨ v 20 ∨ v 5 ∨ v 444 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b138 : ¬ v 138 := u20x0 (d18215 v h) b35 b254 (neg2 b58) b21 b443 b60 (neg2 b2) b253 b94 b27 b222 (neg2 b102) (neg2 b101) b507 b20 b5 b444 (neg2 b18) (neg2 b9)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b136 : v 136 := u4x2 (d10378 v h) (neg2 b62) b137 b138
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b252 : v 252 := u6x4 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b253
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  have b1 : ¬ v 1 := u4x0 h.g0.c5 (neg2 b11) (neg2 b3) (neg2 b12)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d18217 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 87 ∨ ¬ v 58 ∨ v 443 ∨ v 27 ∨ ¬ v 101 ∨ v 5 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  exact u10x10 (d14136 v h) (neg2 b58) b27 (neg2 b87) b291 b339 b443 (neg2 b101) b444 (neg2 b62) b5

theorem d18218 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 325 ∨ v 277 ∨ v 17 ∨ ¬ v 58 ∨ ¬ v 93 ∨ ¬ v 86 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b328 : ¬ v 328 := u3x0 h.g19.c1703 (neg2 b102) b33
  exact u8x8 (d17679 v h) (neg2 b86) (neg2 b93) b280 b328 b325 b277 b17 (neg2 b58)

theorem d18219 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 21 ∨ v 443 ∨ v 60 ∨ ¬ v 2 ∨ v 137 ∨ v 253 ∨ ¬ v 93 ∨ ¬ v 31 ∨ v 94 ∨ v 27 ∨ ¬ v 177 ∨ ¬ v 102 ∨ v 194 ∨ ¬ v 101 ∨ v 507 ∨ v 20 ∨ v 79 ∨ v 5 ∨ v 444 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b177 : v 177 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : ¬ v 8 := u22x0 (d18216 v h) (neg2 b58) b21 b443 b60 (neg2 b2) b137 b253 (neg2 b93) b94 b27 (neg2 b177) (neg2 b102) (neg2 b101) b507 b20 b5 b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b12 : v 12 := u2x1 h.g12.c1077 (neg2 b217)
  have b172 : ¬ v 172 := u3x0 h.g10.c901 (neg2 b87) b27
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b138 : ¬ v 138 := u9x0 (d18217 v h) (neg2 b87) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b136 : v 136 := u4x2 (d10378 v h) (neg2 b62) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b252 : v 252 := u6x4 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b253
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c5 (neg2 b11) (neg2 b3) (neg2 b12)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b33 : v 33 := u8x0 (d18218 v h) b325 b277 b17 (neg2 b58) (neg2 b93) (neg2 b86) (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d18220 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  exact u3x3 h.g10.c906 (neg2 b173) (neg2 b91) b5

theorem d18221 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 85 ∨ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b2 : v 2 := u6x4 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b142
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b94 : ¬ v 94 := u2x1 h.g11.c955 (neg2 b188)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b253 : v 253 := u24x6 (d18219 v h) (neg2 b58) b21 b443 b60 (neg2 b2) b137 (neg2 b93) (neg2 b31) b94 b27 (neg2 b177) (neg2 b102) b194 (neg2 b101) b507 b20 b79 b5 b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b92 : ¬ v 92 := u2x1 h.g14.c1217 (neg2 b253)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b550 : v 550 := u6x5 (d10144 v h) b23 (neg2 b311) (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18222 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 24 ∨ v 217 ∨ v 11 ∨ ¬ v 19 ∨ v 153 ∨ v 157 ∨ v 142 ∨ v 152 ∨ v 137 ∨ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b94 : ¬ v 94 := u5x0 (d13677 v h) (neg2 b19) (neg2 b138) (neg2 b18) (neg2 b173)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b78 : ¬ v 78 := u6x0 (d9885 v h) (neg2 b72) b254 b10 b252 b253
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b34 : ¬ v 34 := u14x4 (d14076 v h) (neg2 b24) b10 (neg2 b377) (neg2 b19) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b7 : ¬ v 7 := u11x5 (d13958 v h) b78 (neg2 b75) (neg2 b57) b2 b34 b159 b144 (neg2 b36) b157 b142
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : v 608 := u16x2 (d18057 v h) b11 b79 b7 b20 b179 b213 (neg2 b101) b27 (neg2 b29) (neg2 b93) b5 b444 (neg2 b58) b443 (neg2 b9)
  exact u2x2 h.g38.c3394 (neg2 b608) b66

theorem d18223 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b300 : ¬ v 300 := u1x0 (d17289 v h) 
  have b348 : ¬ v 348 := u1x0 (d17299 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b13 : v 13 := u13x0 (d18221 v h) b85 b27 b20 b208 b79 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b87 : ¬ v 87 := u2x1 h.g11.c952 (neg2 b187)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b2 : v 2 := u22x0 (d18222 v h) (neg2 b24) b217 b11 (neg2 b19) b153 b157 b142 b152 b137 b27 b20 b208 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b608 : v 608 := u10x2 (d18055 v h) b23 b31 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b37 : ¬ v 37 := u4x3 h.g5.c439 (neg2 b28) (neg2 b29) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g5.c442 (neg2 b28) (neg2 b32) (neg2 b36)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b508 : ¬ v 508 := u3x0 h.g29.c2559 (neg2 b66) b40
  exact u12x12 (d6374 v h) (neg2 b86) b508 b303 b351 b21 b304 b352 b301 b349 b507 b348 b300

theorem d18225 (v : Nat → Prop) (h : Inputs v) : v 253 ∨ v 26 ∨ v 283 ∨ v 35 ∨ v 544 ∨ ¬ v 24 ∨ v 152 ∨ ¬ v 19 ∨ ¬ v 85 ∨ v 208 ∨ v 543 ∨ v 411 ∨ ¬ v 377 ∨ v 443 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : ¬ v 253 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b78 : ¬ v 78 := u6x0 (d9885 v h) (neg2 b72) b254 b10 b252 b253
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b34 : ¬ v 34 := u14x4 (d14076 v h) (neg2 b24) b10 (neg2 b377) (neg2 b19) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b329 : ¬ v 329 := u9x0 (d18051 v h) b16 b34 b612 b4 b544 (neg2 b102) (neg2 b85) b543
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  exact u4x4 (d10417 v h) b60 b414 b413 b411

theorem d18226 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 86 ∨ v 361 ∨ v 313 ∨ ¬ v 93 ∨ v 576 ∨ ¬ v 102 ∨ v 575 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b39 : ¬ v 39 := u4x3 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b36)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  exact u9x9 (d18032 v h) (neg2 b86) b23 b364 b316 b361 b313 b576 (neg2 b93) b575

theorem d18227 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 17 ∨ v 508 ∨ ¬ v 31 ∨ ¬ v 93 ∨ v 576 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b299 : ¬ v 299 := u8x0 (d12128 v h) b576 b444 b575 b443 b23 b21 (neg2 b93)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b445 : v 445 := u5x2 (d10345 v h) b21 (neg2 b347) b443 b444
  exact u3x3 h.g26.c2314 (neg2 b445) (neg2 b311) b23

theorem d18228 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 85 ∨ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b187 : ¬ v 187 := u2x0 h.g11.c953 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b94 : ¬ v 94 := u2x1 h.g11.c955 (neg2 b188)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b14 : ¬ v 14 := u11x0 (d18226 v h) (neg2 b8) (neg2 b19) (neg2 b86) b361 b313 (neg2 b93) b576 (neg2 b102) b575 (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b33 : v 33 := u3x2 h.g7.c619 (neg2 b68) (neg2 b81)
  have b34 : ¬ v 34 := u14x4 (d14076 v h) (neg2 b24) b10 (neg2 b377) (neg2 b19) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b17 : ¬ v 17 := u4x0 h.g4.c343 (neg2 b24) (neg2 b33) (neg2 b40)
  have b26 : ¬ v 26 := u11x0 (d18227 v h) b17 b508 (neg2 b31) (neg2 b93) b576 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18)
  have b283 : ¬ v 283 := u3x0 h.g15.c1355 (neg2 b81) b34
  exact u18x18 (d18225 v h) b253 b26 b283 b35 b544 (neg2 b24) b152 (neg2 b19) (neg2 b85) b208 b543 b411 (neg2 b377) b443 b444 (neg2 b18) (neg2 b6) b10

theorem d18229 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 24 ∨ ¬ v 13 ∨ ¬ v 93 ∨ v 27 ∨ v 576 ∨ ¬ v 101 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b32 : ¬ v 32 := u4x3 h.g0.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : v 608 := u10x2 (d18055 v h) b23 b31 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  exact u2x2 h.g38.c3394 (neg2 b608) b66

theorem d18230 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 15 ∨ v 16 ∨ v 142 ∨ ¬ v 85 ∨ v 243 ∨ ¬ v 58 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b612 : v 612 := u8x3 (d18013 v h) b15 b142 b16 (neg2 b102) (neg2 b85) b2 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d18231 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b85 : v 85 := u12x0 (d18223 v h) b27 b20 b208 b79 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b13 : v 13 := u14x0 (d18228 v h) (neg2 b85) b27 b20 b208 b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b19 : v 19 := u9x0 (d17888 v h) b292 b340 (neg2 b93) (neg2 b86) b289 b337 b444 b443
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b15 : ¬ v 15 := u12x0 (d18229 v h) (neg2 b24) (neg2 b13) (neg2 b93) b27 b576 (neg2 b101) (neg2 b58) b443 (neg2 b29) b444 (neg2 b9)
  have b2 : v 2 := u8x0 (d18230 v h) b15 b16 b142 (neg2 b85) b243 (neg2 b58) b10
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b608 : v 608 := u10x2 (d18055 v h) b23 b31 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  have b66 : v 66 := u2x1 h.g38.c3394 (neg2 b608)
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b38 : ¬ v 38 := u4x3 h.g5.c440 (neg2 b28) (neg2 b30) (neg2 b36)
  have b22 : ¬ v 22 := u4x0 h.g4.c335 (neg2 b24) (neg2 b30) (neg2 b32)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u9x9 (d18044 v h) b22 (neg2 b86) b310 b358 b355 b307 b548 (neg2 b93) b547

theorem d18232 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 153 ∨ v 253 ∨ v 218 ∨ v 333 ∨ v 285 ∨ v 291 ∨ v 339 ∨ v 331 ∨ v 283 ∨ v 223 ∨ v 152 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b87 : ¬ v 87 := u9x0 (d17728 v h) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b252 : v 252 := u6x4 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b253
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  exact u11x11 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444

theorem d18233 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 8 ∨ ¬ v 17 ∨ v 153 ∨ v 333 ∨ ¬ v 138 ∨ v 331 ∨ v 283 ∨ v 152 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b94 : ¬ v 94 := u3x1 h.g9.c770 (neg2 b138) b26
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b87 : ¬ v 87 := u9x0 (d17728 v h) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)
  exact u9x9 (d13633 v h) b87 b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)

theorem d18235 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 24 ∨ v 19 ∨ v 253 ∨ v 291 ∨ v 339 ∨ ¬ v 173 ∨ ¬ v 93 ∨ ¬ v 27 ∨ v 576 ∨ ¬ v 102 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d18236 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ ¬ v 93 ∨ v 576 ∨ ¬ v 58 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b323 : ¬ v 323 := u7x0 (d12003 v h) b576 b444 b17 b575 b19 (neg2 b93)
  have b275 : ¬ v 275 := u6x0 (d12004 v h) b576 b444 b17 b19 (neg2 b93)
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d18237 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 24 ∨ v 19 ∨ v 153 ∨ v 253 ∨ v 291 ∨ v 339 ∨ ¬ v 138 ∨ v 331 ∨ v 283 ∨ ¬ v 93 ∨ v 152 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b8 : v 8 := u12x1 (d18233 v h) b26 (neg2 b17) b153 b333 (neg2 b138) b331 b283 b152 b20 (neg2 b101) (neg2 b68)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  exact u20x20 (d18235 v h) (neg2 b8) (neg2 b3) (neg2 b24) b19 b253 b291 b339 (neg2 b173) (neg2 b93) (neg2 b27) b576 (neg2 b102) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b6) b10

theorem d18239 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 508 ∨ ¬ v 26 ∨ v 333 ∨ v 285 ∨ v 291 ∨ v 339 ∨ v 331 ∨ v 283 ∨ ¬ v 27 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 411 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b35 : v 35 := u11x7 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b336 b288 b444
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b60 : v 60 := u11x10 (d14354 v h) (neg2 b88) b331 b283 (neg2 b62) b334 b286 b34 b333 b285 b411
  exact u3x3 h.g29.c2554 (neg2 b508) (neg2 b60) b34

theorem d18240 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 31 ∨ ¬ v 92 ∨ ¬ v 138 ∨ v 331 ∨ v 283 ∨ ¬ v 93 ∨ v 152 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b19 : ¬ v 19 := u22x0 (d18232 v h) b153 b253 b218 b333 b285 b291 b339 b331 b283 b223 b152 (neg2 b27) b20 b208 b289 b337 b443 b444 (neg2 b18) (neg2 b6) b10
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b572 : ¬ v 572 := u2x0 h.g34.c3015 b65
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b26 : v 26 := u23x0 (d18237 v h) (neg2 b24) b19 b153 b253 b291 b339 (neg2 b138) b331 b283 (neg2 b93) b152 (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b95 : ¬ v 95 := u4x0 (d10461 v h) (neg2 b26) (neg2 b27) (neg2 b138)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b88 : ¬ v 88 := u16x0 (d18239 v h) (neg2 b508) (neg2 b26) b333 b285 b291 b339 b331 b283 (neg2 b27) (neg2 b102) b289 b337 b411 b443 b444
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b359 : ¬ v 359 := u3x1 h.g38.c3418 (neg2 b610) b31
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  exact u5x5 (d10481 v h) b3 (neg2 b275) b574 b572 (neg2 b92)

theorem d18241 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 87 ∨ v 153 ∨ v 333 ∨ v 285 ∨ v 331 ∨ v 283 ∨ v 152 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  exact u9x9 (d17728 v h) (neg2 b87) b286 b333 b285 b26 b334 b283 b331 (neg2 b78)

theorem d18242 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 93 ∨ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b19 : ¬ v 19 := u22x0 (d18232 v h) b153 b253 b218 b333 b285 b291 b339 b331 b283 b223 b152 (neg2 b27) b20 b208 b289 b337 b443 b444 (neg2 b18) (neg2 b6) b10
  have b24 : ¬ v 24 := u20x0 (d18240 v h) b31 (neg2 b92) (neg2 b138) b331 b283 (neg2 b93) b152 (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b26 : v 26 := u9x0 (d18241 v h) (neg2 b87) b153 b333 b285 b331 b283 b152 (neg2 b101)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b88 : ¬ v 88 := u16x0 (d18239 v h) (neg2 b508) (neg2 b26) b333 b285 b291 b339 b331 b283 (neg2 b27) (neg2 b102) b289 b337 b411 b443 b444
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d18243 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 31 ∨ ¬ v 138 ∨ v 612 ∨ ¬ v 24 ∨ ¬ v 19 ∨ v 60 ∨ v 21 ∨ v 157 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 507 ∨ v 411 ∨ ¬ v 377 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b78 : ¬ v 78 := u6x0 (d9885 v h) (neg2 b72) b254 b10 b252 b253
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b34 : ¬ v 34 := u14x4 (d14076 v h) (neg2 b24) b10 (neg2 b377) (neg2 b19) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  have b37 : v 37 := u10x1 (d14382 v h) b612 b508 b21 (neg2 b102) b34 b507 (neg2 b138) b411 b60
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b39 : ¬ v 39 := u4x3 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37)
  exact u2x2 h.g9.c832 (neg2 b158) b39

theorem d18244 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 138 ∨ v 219 ∨ ¬ v 19 ∨ v 334 ∨ v 286 ∨ v 26 ∨ v 85 ∨ ¬ v 27 ∨ v 159 ∨ v 154 ∨ ¬ v 18 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b78 : v 78 := u10x0 (d14173 v h) b152 b157 b154 b159 b34 b26 (neg2 b27) (neg2 b35) (neg2 b62)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : v 283 := u9x6 (d17728 v h) (neg2 b87) b286 b333 b285 b26 b334 b331 (neg2 b78)
  exact u3x3 h.g15.c1352 (neg2 b283) (neg2 b78) b4

theorem d18245 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 24 ∨ ¬ v 19 ∨ v 26 ∨ v 21 ∨ v 85 ∨ ¬ v 27 ∨ v 208 ∨ v 289 ∨ v 337 ∨ v 507 ∨ v 411 ∨ ¬ v 377 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b35 : ¬ v 35 := u13x0 (d18244 v h) (neg2 b138) b219 (neg2 b19) b334 b286 b26 b85 (neg2 b27) b159 b154 (neg2 b18) (neg2 b6)
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b31 : ¬ v 31 := u21x1 (d18243 v h) b35 (neg2 b138) b612 (neg2 b24) (neg2 b19) b60 b21 b157 (neg2 b102) b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b78 : ¬ v 78 := u6x0 (d9885 v h) (neg2 b72) b254 b10 b252 b253
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d18246 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 17 ∨ v 22 ∨ ¬ v 86 ∨ ¬ v 93 ∨ v 20 ∨ ¬ v 58 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b550 : v 550 := u6x5 (d10144 v h) b23 (neg2 b311) (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18247 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 19 ∨ v 26 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 93 ∨ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b138 : ¬ v 138 := u19x0 (d18245 v h) (neg2 b24) (neg2 b19) b26 b21 b85 (neg2 b27) b208 b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b136 : v 136 := u4x2 (d10378 v h) (neg2 b62) b137 b138
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b23 : v 23 := u9x0 (d18246 v h) b17 b22 (neg2 b86) (neg2 b93) b20 (neg2 b58) b443 b444
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b87 : ¬ v 87 := u8x1 (d18050 v h) b31 b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b252 : v 252 := u6x4 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b253
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d18248 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 93 ∨ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b2 : v 2 := u15x0 (d18242 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b13 : v 13 := u19x0 (d18247 v h) (neg2 b19) b26 b21 (neg2 b2) (neg2 b93) b85 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b31 : ¬ v 31 := u4x3 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2091 (neg2 b390) (neg2 b335)

theorem d18249 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 93 ∨ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b2 : v 2 := u15x0 (d18242 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b19 : ¬ v 19 := u16x0 (d18248 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b88 : ¬ v 88 := u11x0 (d6337 v h) b313 b361 b316 b364 b39 (neg2 b93) b576 b360 b312 b575
  have b23 : v 23 := u9x1 (d18032 v h) (neg2 b86) b364 b316 b361 b313 b576 (neg2 b93) b575
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b25 : ¬ v 25 := u4x2 h.g3.c314 (neg2 b17) (neg2 b23) (neg2 b31)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b3 : ¬ v 3 := u4x0 h.g2.c175 (neg2 b16) (neg2 b17) (neg2 b24)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b153 : v 153 := u15x10 (d18039 v h) b78 b157 (neg2 b86) b289 b337 (neg2 b27) b152 b154 (neg2 b102) b158 (neg2 b93) b444 (neg2 b18) b443
  have b34 : v 34 := u10x5 (d14173 v h) b78 b152 b157 b154 b159 b26 (neg2 b27) (neg2 b35) (neg2 b62)
  have b94 : ¬ v 94 := u2x1 h.g9.c817 (neg2 b153)
  have b92 : v 92 := u2x1 h.g9.c816 (neg2 b153)
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b212 : v 212 := u10x9 (d13556 v h) b94 b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2)
  have b87 : ¬ v 87 := u12x1 (d17814 v h) b280 b279 b327 b25 b1 b243 b5 (neg2 b29) (neg2 b27) (neg2 b58) b59
  exact u2x2 h.g12.c1061 (neg2 b212) b87

theorem d18250 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 3 ∨ v 31 ∨ v 19 ∨ ¬ v 93 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ v 444 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b87 : ¬ v 87 := u8x1 (d18050 v h) b31 b361 b313 b576 (neg2 b101) (neg2 b93) b575
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b35 : v 35 := u12x0 (d5708 v h) b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443
  have b23 : v 23 := u9x1 (d18032 v h) (neg2 b86) b364 b316 b361 b313 b576 (neg2 b93) b575
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b218 : v 218 := u11x5 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b20 (neg2 b3) b8 (neg2 b17) b223
  exact u2x2 h.g12.c1080 (neg2 b218) b14

theorem d18252 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 87 ∨ v 4 ∨ v 153 ∨ v 26 ∨ v 152 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  exact u9x9 (d18241 v h) b26 (neg2 b87) b153 b333 b285 b331 b283 b152 (neg2 b101)

theorem d18253 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 86 ∨ v 22 ∨ v 23 ∨ v 548 ∨ v 547 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b550 : v 550 := u6x5 (d10144 v h) b23 (neg2 b311) (neg2 b86) b548 b547
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2776 (neg2 b550) b353

theorem d18254 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 87 ∨ v 608 ∨ v 30 ∨ v 31 ∨ ¬ v 101 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b554 : ¬ v 554 := u3x0 h.g32.c2823 (neg2 b359) b31
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b305 : v 305 := u5x0 (d10151 v h) b554 b552 b551 (neg2 b87)
  exact u6x6 (d10267 v h) b30 (neg2 b305) b610 b608 (neg2 b101) b607

theorem d18255 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 608 ∨ v 22 ∨ v 30 ∨ v 23 ∨ v 31 ∨ ¬ v 93 ∨ v 576 ∨ ¬ v 101 ∨ ¬ v 58 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b552 : ¬ v 552 := u2x0 h.g32.c2800 b64
  have b551 : ¬ v 551 := u2x0 h.g32.c2786 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b359 : ¬ v 359 := u7x0 (d18254 v h) (neg2 b87) b608 b30 b31 (neg2 b101) (neg2 b58)
  have b578 : ¬ v 578 := u2x0 h.g35.c3073 b359
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b554 : v 554 := u6x2 (d10155 v h) b31 (neg2 b311) b552 b551 (neg2 b87)
  have b353 : ¬ v 353 := u5x1 (d10347 v h) b22 b445 b443 b444
  exact u2x2 h.g32.c2817 (neg2 b554) b353

theorem d18256 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 23 ∨ ¬ v 13 ∨ ¬ v 3 ∨ v 31 ∨ v 325 ∨ v 277 ∨ ¬ v 17 ∨ v 339 ∨ v 291 ∨ ¬ v 93 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 444 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b35 : v 35 := u11x7 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b336 b288 b444
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b87 : ¬ v 87 := u12x0 (d18255 v h) b608 b22 b30 b23 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58) b443 b444
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b218 : v 218 := u11x5 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b20 (neg2 b3) b8 (neg2 b17) b223
  have b327 : ¬ v 327 := u3x0 h.g19.c1695 (neg2 b94) b25
  have b279 : ¬ v 279 := u3x0 h.g15.c1323 (neg2 b94) b25
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b323 : ¬ v 323 := u7x6 (d10066 v h) b33 (neg2 b88) b328 b325 b324 b327
  have b275 : ¬ v 275 := u7x6 (d10012 v h) b33 (neg2 b88) b280 b277 b276 b279
  have b11 : ¬ v 11 := u4x0 h.g0.c26 (neg2 b13) (neg2 b12) (neg2 b14)
  have b402 : ¬ v 402 := u2x0 h.g24.c2123 b323
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  exact u5x5 (d9722 v h) b59 (neg2 b380) b11 b401 b402

theorem d18257 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 193 ∨ v 19 ∨ ¬ v 93 ∨ ¬ v 102 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b86 : ¬ v 86 := u9x3 (d17882 v h) b19 (neg2 b93) b35 (neg2 b102) b289 b337 b444 b443
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  exact u2x2 h.g11.c965 (neg2 b192) b86

theorem d18258 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ ¬ v 94 ∨ v 608 ∨ v 25 ∨ v 31 ∨ ¬ v 93 ∨ v 576 ∨ ¬ v 101 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u6x6 (d4432 v h) (neg2 b58) b375 b608 b25 b610 (neg2 b101)

theorem d18259 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 23 ∨ ¬ v 3 ∨ v 31 ∨ v 1 ∨ v 19 ∨ ¬ v 93 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ v 444 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b35 : v 35 := u10x0 (d18257 v h) b193 b19 (neg2 b93) (neg2 b102) b79 b289 b337 b443 b444
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b87 : ¬ v 87 := u8x1 (d17745 v h) b33 b328 b280 b25 (neg2 b95) b1 (neg2 b58)
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b311 : v 311 := u9x0 (d18258 v h) (neg2 b94) b608 b25 b31 (neg2 b93) b576 (neg2 b101) (neg2 b58)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b359 : ¬ v 359 := u5x1 (d10348 v h) b23 b445 b443 b444
  have b390 : ¬ v 390 := u2x0 h.g23.c2091 (neg2 b335)
  have b582 : ¬ v 582 := u2x0 h.g35.c3114 b359
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : ¬ v 275 := u5x1 (d10483 v h) b25 b582 (neg2 b94) b580
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d18260 (v : Nat → Prop) (h : Inputs v) : v 333 ∨ ¬ v 87 ∨ v 608 ∨ v 283 ∨ v 331 ∨ v 31 ∨ v 26 ∨ v 152 ∨ ¬ v 101 ∨ v 587 := by
  apply Classical.byContradiction
  intro rejected
  have b333 : ¬ v 333 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b285 : v 285 := u9x4 (d18241 v h) b26 (neg2 b87) b153 b333 b331 b283 b152 (neg2 b101)
  have b329 : ¬ v 329 := u7x4 (d10072 v h) (neg2 b87) b26 b334 b331 b333 b330
  have b96 : v 96 := u2x1 h.g15.c1364 (neg2 b285)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b359 : v 359 := u4x0 (d10223 v h) (neg2 b96) b587 b588
  have b610 : v 610 := u6x4 (d4425 v h) (neg2 b78) b26 b608 b414 (neg2 b101)
  exact u3x3 h.g38.c3418 (neg2 b610) (neg2 b359) b31

theorem d18261 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b2 : v 2 := u15x0 (d18242 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b19 : ¬ v 19 := u16x0 (d18248 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b31 : ¬ v 31 := u16x0 (d18249 v h) (neg2 b93) b85 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b13 : v 13 := u13x0 (d18250 v h) (neg2 b3) b31 b19 (neg2 b93) b20 b208 b79 (neg2 b58) b443 b5 b444 (neg2 b6)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b252 : ¬ v 252 := u21x0 (d18256 v h) b23 (neg2 b13) (neg2 b3) b31 b325 b277 (neg2 b17) b339 b291 (neg2 b93) (neg2 b27) b20 b208 b289 b337 (neg2 b58) b443 b59 b444 (neg2 b6)
  have b95 : ¬ v 95 := u17x0 (d18259 v h) b23 (neg2 b3) b31 b1 b19 (neg2 b93) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 b444 (neg2 b6)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b333 : v 333 := u10x0 (d18260 v h) (neg2 b87) b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b610 : v 610 := u6x2 (d10266 v h) b31 (neg2 b311) b608 (neg2 b101) b607
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d18262 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 361 ∨ ¬ v 31 ∨ v 280 ∨ ¬ v 3 ∨ v 22 ∨ ¬ v 78 ∨ ¬ v 11 ∨ v 60 ∨ ¬ v 172 ∨ ¬ v 27 ∨ v 20 ∨ v 243 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b23 : ¬ v 23 := u4x1 h.g3.c325 (neg2 b19) (neg2 b27) (neg2 b31)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b311 : ¬ v 311 := u8x0 (d18253 v h) (neg2 b86) b22 b23 b548 b547 b443 b444
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b252 : v 252 := u6x4 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b253
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b1 : ¬ v 1 := u4x0 h.g0.c5 (neg2 b11) (neg2 b3) (neg2 b12)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b217 : v 217 := u6x5 (d9860 v h) b80 (neg2 b72) b218 b219 b8
  have b508 : v 508 := u10x2 (d14012 v h) (neg2 b102) (neg2 b379) b612 b34 b37 b10 b411 b507 b60
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b359 : ¬ v 359 := u6x3 (d10111 v h) b39 (neg2 b88) b364 b361 b360
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  exact u12x12 (d17814 v h) b280 (neg2 b87) b279 b327 b25 b1 b243 b5 (neg2 b29) (neg2 b27) (neg2 b58) b59

theorem d18263 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 17 ∨ v 253 ∨ v 310 ∨ v 358 ∨ ¬ v 3 ∨ v 30 ∨ ¬ v 78 ∨ ¬ v 172 ∨ v 193 ∨ v 20 ∨ v 194 ∨ v 79 ∨ v 547 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b353 : ¬ v 353 := u6x4 (d10099 v h) b30 (neg2 b94) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10043 v h) b30 (neg2 b94) b310 b307 b306
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  exact u5x5 (d10143 v h) b305 (neg2 b86) b548 b547 b550

theorem d18264 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ v 8 ∨ v 1 ∨ ¬ v 17 ∨ ¬ v 508 ∨ v 253 ∨ v 218 ∨ v 361 ∨ v 313 ∨ ¬ v 31 ∨ v 280 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 172 ∨ ¬ v 27 ∨ v 20 ∨ v 243 ∨ ¬ v 58 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b217 : v 217 := u11x2 (d13885 v h) b80 b222 (neg2 b73) (neg2 b72) b218 b20 (neg2 b3) b8 (neg2 b17) b223
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b87 : v 87 := u2x1 h.g12.c1075 (neg2 b217)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b252 : v 252 := u6x4 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b253
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b35 : v 35 := u3x2 h.g10.c902 (neg2 b172) (neg2 b88)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b65 : ¬ v 65 := u5x0 (d14191 v h) (neg2 b27) (neg2 b508) (neg2 b35) (neg2 b476)
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b311 : ¬ v 311 := u6x5 (d10055 v h) b39 (neg2 b88) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10111 v h) b39 (neg2 b88) b364 b361 b360
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b279 : ¬ v 279 := u2x0 h.g15.c1319 b96
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  exact u12x12 (d17814 v h) b280 (neg2 b87) b279 b327 b25 b1 b243 b5 (neg2 b29) (neg2 b27) (neg2 b58) b59

theorem d18265 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 95 ∨ v 19 ∨ ¬ v 86 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  exact u12x12 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 (neg2 b86) b289 b337 b443

theorem d18266 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 33 ∨ v 39 ∨ v 612 ∨ v 13 ∨ ¬ v 102 ∨ ¬ v 381 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b405 : ¬ v 405 := u2x0 h.g24.c2132 (neg2 b311)
  have b614 : v 614 := u5x2 (d10277 v h) b39 (neg2 b311) b612 (neg2 b102)
  have b406 : v 406 := u5x2 (d9724 v h) b59 (neg2 b381) b405 b13
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  exact u2x2 h.g24.c2134 (neg2 b406) b323

theorem d18267 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 19 ∨ v 13 ∨ ¬ v 31 ∨ ¬ v 3 ∨ v 30 ∨ v 26 ∨ v 21 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 172 ∨ v 193 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b8 : ¬ v 8 := u16x0 (d18263 v h) (neg2 b17) b253 b310 b358 (neg2 b3) b30 (neg2 b78) (neg2 b172) b193 b20 b194 b79 b547 (neg2 b6) b10
  have b223 : v 223 := u23x0 (d18264 v h) b8 b1 (neg2 b17) (neg2 b508) b253 b218 b361 b313 (neg2 b31) b280 b25 (neg2 b3) (neg2 b78) (neg2 b172) (neg2 b27) b20 b243 (neg2 b58) b59 b5 (neg2 b29) b10
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b35 : v 35 := u9x0 (d18265 v h) (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b311 : ¬ v 311 := u8x0 (d18266 v h) b33 b39 b612 b13 (neg2 b102) (neg2 b381) b59
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b365 : ¬ v 365 := u3x1 h.g35.c3121 (neg2 b582) b32
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  exact u6x6 (d4432 v h) (neg2 b58) b375 b608 b25 b610 (neg2 b101)

theorem d18268 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 11 ∨ v 60 ∨ ¬ v 2 ∨ ¬ v 172 ∨ v 193 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b19 : ¬ v 19 := u22x0 (d18262 v h) b361 (neg2 b31) b280 (neg2 b3) b22 (neg2 b78) (neg2 b11) b60 (neg2 b172) (neg2 b27) b20 b243 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b17 : ¬ v 17 := u25x0 (d18267 v h) b19 b13 (neg2 b31) (neg2 b3) b30 b26 b21 (neg2 b78) (neg2 b2) (neg2 b172) b193 (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b275 : ¬ v 275 := u7x0 (d16452 v h) b548 (neg2 b86) b19 b444 b17 b443
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : ¬ v 323 := u8x5 (d16234 v h) b17 b19 (neg2 b287) b576 b548 (neg2 b75) (neg2 b58)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d18269 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 38 ∨ v 13 ∨ v 31 ∨ v 25 ∨ v 30 ∨ ¬ v 78 ∨ ¬ v 86 ∨ ¬ v 27 ∨ v 548 ∨ ¬ v 101 ∨ ¬ v 58 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b28 : ¬ v 28 := u4x3 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b36) (neg2 b38)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  have b359 : v 359 := u10x3 (d18082 v h) b65 b307 b355 b311 b310 b358 b548 (neg2 b86) (neg2 b58)
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  exact u6x6 (d4432 v h) (neg2 b58) b375 b608 b25 b610 (neg2 b101)

theorem d18270 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 7 ∨ v 252 ∨ v 361 ∨ v 313 ∨ v 213 ∨ ¬ v 19 ∨ v 31 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 101 ∨ v 583 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  have b212 : v 212 := u6x4 (d9856 v h) b80 (neg2 b57) b7 b213 b214
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  exact u10x10 (d5699 v h) b31 b313 b361 (neg2 b476) (neg2 b95) (neg2 b101) (neg2 b87) b360 b312 b583

theorem d18271 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 13 ∨ ¬ v 19 ∨ v 31 ∨ v 25 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 11 ∨ ¬ v 2 ∨ ¬ v 136 ∨ ¬ v 172 ∨ v 193 ∨ v 20 ∨ v 194 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b24 : ¬ v 24 := u15x0 (d18270 v h) b7 b252 b361 b313 b213 (neg2 b19) b31 (neg2 b78) (neg2 b2) (neg2 b101) b583 (neg2 b18) (neg2 b6) b10
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b87 : ¬ v 87 := u9x0 (d5824 v h) (neg2 b94) b286 b334 b330 b282 (neg2 b78) b4 b26
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b214 : v 214 := u6x1 (d5419 v h) (neg2 b62) b212 (neg2 b136) b213 b7
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b1 : ¬ v 1 := u4x0 h.g0.c7 (neg2 b15) (neg2 b3) (neg2 b16)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u8x8 (d17688 v h) (neg2 b101) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)

theorem d18272 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 217 ∨ v 8 ∨ v 361 ∨ v 313 ∨ ¬ v 19 ∨ v 580 ∨ v 364 ∨ v 316 ∨ ¬ v 86 ∨ v 579 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b14 : ¬ v 14 := u13x1 (d18102 v h) (neg2 b19) (neg2 b24) b361 b313 b580 b364 b316 b8 b217 (neg2 b86) (neg2 b6) b579
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  exact u6x6 (d9860 v h) b80 (neg2 b72) b218 b219 b8 b217

theorem d18273 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 19 ∨ v 31 ∨ ¬ v 3 ∨ v 30 ∨ v 26 ∨ ¬ v 11 ∨ ¬ v 2 ∨ ¬ v 136 ∨ ¬ v 172 ∨ v 193 ∨ v 152 ∨ ¬ v 27 ∨ v 20 ∨ v 194 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b35 : v 35 := u20x0 (d18271 v h) b13 (neg2 b19) b31 b25 (neg2 b3) b26 (neg2 b11) (neg2 b2) (neg2 b136) (neg2 b172) b193 b20 b194 (neg2 b101) b79 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b87 : ¬ v 87 := u10x1 (d18260 v h) b333 b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b24 : ¬ v 24 := u12x0 (d18272 v h) b217 b8 b361 b313 (neg2 b19) b580 b364 b316 (neg2 b86) b579 (neg2 b6)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  exact u6x6 (d4432 v h) (neg2 b58) b375 b608 b25 b610 (neg2 b101)

theorem d18274 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 212 ∨ v 254 ∨ ¬ v 13 ∨ v 17 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 78 ∨ ¬ v 11 ∨ ¬ v 2 ∨ ¬ v 172 ∨ v 193 ∨ v 20 ∨ v 194 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b94 : v 94 := u10x0 (d13556 v h) b7 b20 (neg2 b73) (neg2 b57) b80 (neg2 b18) b222 (neg2 b2) b212
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u8x8 (d17688 v h) (neg2 b101) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)

theorem d18275 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 31 ∨ ¬ v 3 ∨ v 30 ∨ v 26 ∨ ¬ v 11 ∨ ¬ v 2 ∨ ¬ v 136 ∨ ¬ v 172 ∨ v 193 ∨ v 152 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b13 : v 13 := u21x0 (d18273 v h) (neg2 b19) b31 (neg2 b3) b30 b26 (neg2 b11) (neg2 b2) (neg2 b136) (neg2 b172) b193 b152 (neg2 b27) b20 b194 (neg2 b101) b79 (neg2 b58) (neg2 b18) (neg2 b6) b10
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b311 : ¬ v 311 := u8x0 (d18253 v h) (neg2 b86) b22 b23 b548 b547 b443 b444
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b87 : ¬ v 87 := u10x1 (d18260 v h) b333 b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b35 : v 35 := u19x0 (d18274 v h) b212 b254 (neg2 b13) b17 b25 (neg2 b3) (neg2 b78) (neg2 b11) (neg2 b2) (neg2 b172) b193 b20 b194 (neg2 b101) b79 (neg2 b58) (neg2 b18) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  exact u8x8 (d17688 v h) (neg2 b101) b25 (neg2 b94) (neg2 b86) b325 b277 b17 (neg2 b58)

theorem d18276 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ v 19 ∨ ¬ v 3 ∨ v 21 ∨ ¬ v 78 ∨ ¬ v 172 ∨ ¬ v 27 ∨ v 548 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ ¬ v 377 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b17 : ¬ v 17 := u4x2 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b24)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b275 : ¬ v 275 := u7x0 (d16452 v h) b548 (neg2 b86) b19 b444 b17 b443
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  exact u2x2 h.g23.c2087 (neg2 b389) b275

theorem d18277 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 24 ∨ v 333 ∨ v 361 ∨ v 313 ∨ v 608 ∨ v 8 ∨ v 31 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 78 ∨ ¬ v 86 ∨ v 152 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 58 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b87 : ¬ v 87 := u10x1 (d18260 v h) b333 b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b23 : v 23 := u11x0 (d5087 v h) b316 b364 b360 b312 b580 (neg2 b94) b361 b313 b579 (neg2 b86)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d18278 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ ¬ v 86 ∨ v 20 ∨ ¬ v 58 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b275 : ¬ v 275 := u7x0 (d16452 v h) b548 (neg2 b86) b19 b444 b17 b443
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : ¬ v 323 := u8x5 (d16234 v h) b17 b19 (neg2 b287) b576 b548 (neg2 b75) (neg2 b58)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d18279 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 283 ∨ v 331 ∨ ¬ v 17 ∨ v 608 ∨ v 8 ∨ v 31 ∨ v 25 ∨ ¬ v 3 ∨ v 30 ∨ v 26 ∨ v 152 ∨ v 20 ∨ ¬ v 101 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b87 : ¬ v 87 := u10x1 (d18260 v h) b333 b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b375 : ¬ v 375 := u3x0 h.g23.c2070 (neg2 b359) b13
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  exact u6x6 (d4432 v h) (neg2 b58) b375 b608 b25 b610 (neg2 b101)

theorem d18280 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b93 : ¬ v 93 := u15x0 (d18261 v h) b85 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b136 : v 136 := u4x2 (d10378 v h) (neg2 b62) b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b60 : ¬ v 60 := u3x0 (d10456 v h) b137 b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b31 : ¬ v 31 := u21x0 (d18268 v h) (neg2 b3) (neg2 b78) (neg2 b11) b60 (neg2 b2) (neg2 b172) b193 (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b19 : ¬ v 19 := u21x0 (d18275 v h) b31 (neg2 b3) b30 b26 (neg2 b11) (neg2 b2) (neg2 b136) (neg2 b172) b193 b152 (neg2 b27) b20 b208 b79 (neg2 b58) b443 b444 (neg2 b18) (neg2 b6) b10
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u20x0 (d18276 v h) b81 b19 (neg2 b3) b21 (neg2 b78) (neg2 b172) (neg2 b27) b548 (neg2 b102) b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b13 : v 13 := u15x0 (d18279 v h) b283 b331 (neg2 b17) b608 b8 b31 b25 (neg2 b3) b30 b26 b152 b20 (neg2 b101) (neg2 b58)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b311 : ¬ v 311 := u8x0 (d18253 v h) (neg2 b86) b22 b23 b548 b547 b443 b444
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b87 : ¬ v 87 := u10x1 (d18260 v h) b333 b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b94 : v 94 := u9x1 (d13633 v h) b87 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b582 : v 582 := u5x1 (d10207 v h) b311 b579 (neg2 b94) b580
  have b359 : v 359 := u2x1 h.g35.c3114 (neg2 b582)
  have b323 : ¬ v 323 := u3x1 h.g35.c3115 (neg2 b582) b25
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u6x6 (d4432 v h) (neg2 b58) b375 b608 b25 b610 (neg2 b101)

theorem d18282 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 38 ∨ ¬ v 137 ∨ v 3 ∨ v 544 ∨ ¬ v 11 ∨ v 218 ∨ v 213 ∨ ¬ v 85 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b8 : ¬ v 8 := u4x0 h.g3.c244 (neg2 b12) (neg2 b36) (neg2 b38)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  exact u4x4 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12) (neg2 b16)

theorem d18283 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 19 ∨ v 136 ∨ v 3 ∨ v 30 ∨ ¬ v 11 ∨ ¬ v 86 ∨ v 213 ∨ ¬ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b93 : ¬ v 93 := u9x1 (d17882 v h) b19 b35 (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b137 : v 137 := u4x1 (d10378 v h) (neg2 b62) b136 b138
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b26 : v 26 := u10x0 (d18282 v h) (neg2 b38) (neg2 b137) b3 b544 (neg2 b11) b218 b213 (neg2 b85) (neg2 b58)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g3.c321 (neg2 b18) (neg2 b24) (neg2 b26)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d18284 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 78 ∨ v 3 ∨ v 30 ∨ ¬ v 11 ∨ ¬ v 86 ∨ v 361 ∨ v 313 ∨ v 213 ∨ ¬ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b35 : v 35 := u23x0 (d18283 v h) b19 b136 b3 b30 (neg2 b11) (neg2 b86) b213 (neg2 b31) (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b39 : ¬ v 39 := u4x3 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b35)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b364 : ¬ v 364 := u3x0 h.g22.c1975 (neg2 b102) b39
  have b316 : ¬ v 316 := u3x0 h.g18.c1603 (neg2 b102) b39
  have b359 : ¬ v 359 := u6x3 (d10107 v h) b14 (neg2 b85) b364 b361 b360
  have b311 : ¬ v 311 := u6x5 (d10051 v h) b14 (neg2 b85) b316 b312 b313
  have b574 : ¬ v 574 := u2x0 h.g34.c3032 b359
  have b92 : ¬ v 92 := u5x4 (d10191 v h) b311 b574 b572 b571
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d18285 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 544 ∨ v 152 ∨ v 222 ∨ ¬ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 543 ∨ v 411 ∨ ¬ v 377 ∨ v 443 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b23 : ¬ v 23 := u4x1 h.g3.c325 (neg2 b19) (neg2 b27) (neg2 b31)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  have b283 : v 283 := u18x2 (d18225 v h) b253 b26 b35 b544 (neg2 b24) b152 (neg2 b19) (neg2 b85) b208 b543 b411 (neg2 b377) b443 b444 (neg2 b18) (neg2 b6) b10
  have b34 : ¬ v 34 := u14x4 (d14076 v h) (neg2 b24) b10 (neg2 b377) (neg2 b19) b444 b443 b253 (neg2 b102) b35 b508 (neg2 b18) b252 (neg2 b6)
  exact u3x3 h.g15.c1355 (neg2 b283) (neg2 b81) b34

theorem d18286 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 30 ∨ ¬ v 11 ∨ ¬ v 86 ∨ v 361 ∨ v 313 ∨ v 213 ∨ ¬ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b19 : ¬ v 19 := u17x0 (d18285 v h) b544 b152 b222 (neg2 b31) (neg2 b85) (neg2 b27) b20 b208 b543 b411 (neg2 b377) b443 b444 (neg2 b18) (neg2 b6) b10
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  exact u24x24 (d18284 v h) b19 b78 b3 b30 (neg2 b11) (neg2 b86) b361 b313 b213 (neg2 b31) (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10

theorem d18288 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 19 ∨ ¬ v 86 ∨ v 253 ∨ ¬ v 31 ∨ v 252 ∨ v 20 ∨ v 547 ∨ v 507 ∨ v 575 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b23 : ¬ v 23 := u4x1 h.g3.c320 (neg2 b18) (neg2 b26) (neg2 b31)
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d18289 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 222 ∨ v 253 ∨ v 252 ∨ v 217 ∨ v 20 ∨ ¬ v 68 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b8 : v 8 := u10x1 (d13491 v h) b94 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b81 : ¬ v 81 := u3x1 h.g7.c619 (neg2 b68) b33
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d18290 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b85 : v 85 := u14x0 (d18280 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b27) (neg2 b31)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b19 : ¬ v 19 := u17x0 (d18285 v h) b544 b152 b222 (neg2 b31) (neg2 b85) (neg2 b27) b20 b208 b543 b411 (neg2 b377) b443 b444 (neg2 b18) (neg2 b6) b10
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b3 : v 3 := u22x0 (d18286 v h) b30 (neg2 b11) (neg2 b86) b361 b313 b213 (neg2 b31) (neg2 b85) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u17x0 (d18288 v h) (neg2 b3) (neg2 b17) b19 (neg2 b86) b253 (neg2 b31) b252 b20 b547 b507 b575 b443 (neg2 b29) b444 (neg2 b18) b10
  have b94 : v 94 := u10x0 (d18289 v h) (neg2 b3) (neg2 b17) b222 b253 b252 b217 b20 (neg2 b68) b10
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b78 : v 78 := u6x0 (d9817 v h) (neg2 b74) b154 b153 b152 b26
  exact u9x9 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282

theorem d18291 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 78 ∨ v 3 ∨ v 153 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b8 : v 8 := u3x2 h.g31.c2723 (neg2 b544) (neg2 b62)
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b66 : ¬ v 66 := u3x1 h.g31.c2726 (neg2 b544) b16
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b40 : v 40 := u8x2 (d4989 v h) (neg2 b102) b35 b612 b508 b443 (neg2 b377) b444
  have b34 : ¬ v 34 := u4x2 h.g4.c349 (neg2 b18) (neg2 b24) (neg2 b40)
  have b37 : v 37 := u10x5 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b10 b411 b507 b60
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g5.c443 (neg2 b29) (neg2 b30) (neg2 b37)
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u6x6 (d9820 v h) b78 (neg2 b75) b158 b159 b157 b34

theorem d18292 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ v 25 ∨ v 30 ∨ ¬ v 86 ∨ v 19 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 208 ∨ v 289 ∨ v 337 ∨ ¬ v 377 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b93 : ¬ v 93 := u9x1 (d17882 v h) b19 b35 (neg2 b86) (neg2 b102) b289 b337 b444 b443
  have b95 : ¬ v 95 := u9x1 (d18265 v h) b35 b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d18293 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 78 ∨ v 3 ∨ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b19 : ¬ v 19 := u17x0 (d18291 v h) b78 b3 b153 (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u20x0 (d18292 v h) b81 b25 b30 (neg2 b86) b19 b3 (neg2 b85) (neg2 b27) b208 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b311 : ¬ v 311 := u8x0 (d18091 v h) b31 b313 b316 b608 b30 (neg2 b101) (neg2 b58)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u7x7 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b283 b282 b285

theorem d18294 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 78 ∨ v 3 ∨ v 153 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b19 : ¬ v 19 := u17x0 (d18291 v h) b78 b3 b153 (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b544 : v 544 := u6x0 (d15775 v h) b12 (neg2 b85) b3 (neg2 b58) b60
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b63 : ¬ v 63 := u3x1 h.g31.c2724 (neg2 b544) b10
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b21 : v 21 := u9x1 (d13753 v h) b575 b508 b576 b19 b443 b444 b507 (neg2 b93)
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b32 : ¬ v 32 := u4x3 h.g4.c333 (neg2 b21) (neg2 b24) (neg2 b29)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  exact u3x3 h.g28.c2433 (neg2 b476) (neg2 b66) b32

theorem d18295 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 30 ∨ ¬ v 11 ∨ v 331 ∨ v 283 ∨ ¬ v 26 ∨ ¬ v 13 ∨ v 19 ∨ v 78 ∨ v 3 ∨ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b381 : v 381 := u2x0 h.g33.c2951 (neg2 b58)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u20x0 (d18292 v h) b81 b25 b30 (neg2 b86) b19 b3 (neg2 b85) (neg2 b27) b208 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b311 : ¬ v 311 := u8x0 (d18105 v h) b608 b14 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b97 : ¬ v 97 := u4x1 (d10231 v h) b311 b592 b591
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b333 : ¬ v 333 := u2x0 h.g19.c1736 b97
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b437 : v 437 := u5x4 (d9920 v h) b60 (neg2 b381) b438 b14
  exact u2x2 h.g25.c2257 (neg2 b437) b281

theorem d18296 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ v 25 ∨ v 339 ∨ v 291 ∨ ¬ v 173 ∨ v 30 ∨ v 3 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 208 ∨ v 289 ∨ v 337 ∨ ¬ v 377 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b77 : v 77 := u1x0 (d17293 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b273 : ¬ v 273 := u2x0 h.g14.c1272 b95
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b51 : ¬ v 51 := u9x0 (d14239 v h) (neg2 b16) b273 (neg2 b29) b81 (neg2 b27) (neg2 b77) b272 (neg2 b6)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b275 : v 275 := u2x1 h.g23.c2087 (neg2 b389)
  have b610 : v 610 := u5x2 (d10488 v h) b25 (neg2 b275) b608 (neg2 b101)
  have b546 : v 546 := u5x2 (d10476 v h) b3 (neg2 b275) b544 (neg2 b85)
  have b353 : ¬ v 353 := u3x1 h.g38.c3417 (neg2 b610) b30
  exact u2x2 h.g31.c2735 (neg2 b546) b353

theorem d18297 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 13 ∨ v 19 ∨ v 78 ∨ v 3 ∨ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b86 : ¬ v 86 := u24x0 (d18295 v h) b30 (neg2 b11) b331 b283 (neg2 b26) (neg2 b13) b19 b78 b3 b31 (neg2 b85) (neg2 b27) b20 b208 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b25 : ¬ v 25 := u4x2 h.g3.c309 (neg2 b17) (neg2 b18) (neg2 b26)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u21x0 (d18296 v h) b81 b25 b339 b291 (neg2 b173) b30 b3 (neg2 b85) (neg2 b27) b208 b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b311 : ¬ v 311 := u8x0 (d18105 v h) b608 b14 b31 b30 (neg2 b101) (neg2 b85) (neg2 b58)
  have b578 : v 578 := u5x2 (d10199 v h) b311 b576 b575 (neg2 b93)
  have b359 : v 359 := u2x1 h.g35.c3073 (neg2 b578)
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b546 : ¬ v 546 := u3x0 h.g31.c2741 (neg2 b359) b14
  have b305 : ¬ v 305 := u6x1 (d10267 v h) b30 b610 b608 (neg2 b101) b607
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d18298 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 24 ∨ ¬ v 16 ∨ v 544 ∨ ¬ v 93 ∨ ¬ v 92 ∨ v 355 ∨ v 307 ∨ ¬ v 85 ∨ ¬ v 101 ∨ v 543 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b354 : ¬ v 354 := u1x0 (d17300 v h) 
  have b306 : ¬ v 306 := u1x0 (d17290 v h) 
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b12 : v 12 := u10x3 (d14175 v h) (neg2 b92) b355 b307 b310 b358 (neg2 b85) b543 b544 (neg2 b62)
  have b22 : ¬ v 22 := u4x2 h.g2.c195 (neg2 b12) (neg2 b16) (neg2 b24)
  have b353 : ¬ v 353 := u6x4 (d10100 v h) b22 (neg2 b93) b354 b355 b358
  have b305 : ¬ v 305 := u6x3 (d10044 v h) b22 (neg2 b93) b310 b307 b306
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d18299 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b31 : ¬ v 31 := u14x0 (d18290 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b85 : v 85 := u14x0 (d18280 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b19 : ¬ v 19 := u17x0 (d18291 v h) b78 b3 b153 (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b13 : v 13 := u18x0 (d18293 v h) b78 b3 b31 (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u17x0 (d18294 v h) b78 b3 b153 (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b11 : ¬ v 11 := u20x0 (d18297 v h) (neg2 b26) (neg2 b13) b19 b78 b3 b31 (neg2 b85) (neg2 b27) b20 b208 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b307 : ¬ v 307 := u3x0 h.g17.c1531 (neg2 b58) b11
  have b355 : ¬ v 355 := u3x0 h.g21.c1903 (neg2 b58) b11
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b88 : ¬ v 88 := u16x0 (d18239 v h) (neg2 b508) (neg2 b26) b333 b285 b291 b339 b331 b283 (neg2 b27) (neg2 b102) b289 b337 b411 b443 b444
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b30 : v 30 := u11x0 (d18298 v h) (neg2 b24) (neg2 b16) b544 (neg2 b93) (neg2 b92) b355 b307 (neg2 b85) (neg2 b101) b543
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b27) (neg2 b30)
  have b60 : v 60 := u6x5 (d15775 v h) b544 b12 (neg2 b85) b3 (neg2 b58)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  have b38 : ¬ v 38 := u4x3 h.g5.c431 (neg2 b26) (neg2 b30) (neg2 b34)
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b310 : ¬ v 310 := u3x0 h.g17.c1557 (neg2 b102) b38
  exact u10x10 (d14175 v h) (neg2 b92) b355 b307 b12 b310 b358 (neg2 b85) b543 b544 (neg2 b62)

theorem d18300 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 16 ∨ ¬ v 24 ∨ ¬ v 13 ∨ v 142 ∨ ¬ v 85 ∨ v 243 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c40 (neg2 b13) (neg2 b18) (neg2 b23)
  have b15 : ¬ v 15 := u4x1 h.g0.c56 (neg2 b13) (neg2 b23) (neg2 b24)
  exact u8x8 (d18230 v h) b2 b15 b16 b142 (neg2 b85) b243 (neg2 b58) b10

theorem d18301 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 78 ∨ ¬ v 3 ∨ v 153 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b23 : ¬ v 23 := u10x0 (d18300 v h) b16 (neg2 b24) (neg2 b13) b142 (neg2 b85) b243 (neg2 b58) (neg2 b18) b10
  have b578 : ¬ v 578 := u6x0 (d17660 v h) b23 b17 b444 (neg2 b58) b443
  have b311 : v 311 := u5x0 (d10199 v h) b576 b578 b575 (neg2 b93)
  have b275 : ¬ v 275 := u5x0 (d10482 v h) b17 b576 b578 (neg2 b93)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2091 (neg2 b390) (neg2 b335)

theorem d18302 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 81 ∨ ¬ v 17 ∨ v 257 ∨ v 21 ∨ ¬ v 3 ∨ v 252 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d18303 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 21 ∨ v 19 ∨ ¬ v 3 ∨ v 31 ∨ ¬ v 85 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b360 : ¬ v 360 := u1x0 (d17301 v h) 
  have b312 : ¬ v 312 := u1x0 (d17291 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b14 : v 14 := u9x5 (d17913 v h) b31 b584 b361 b313 (neg2 b85) (neg2 b101) (neg2 b95) b583
  have b35 : v 35 := u9x0 (d18265 v h) (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b94 : ¬ v 94 := u11x6 (d5087 v h) b23 b316 b364 b360 b312 b580 b361 b313 b579 (neg2 b86)
  exact u10x10 (d13491 v h) b94 b8 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222

theorem d18304 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 331 ∨ v 283 ∨ v 21 ∨ ¬ v 26 ∨ v 19 ∨ v 78 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b35 : v 35 := u9x0 (d18265 v h) (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b433 : ¬ v 433 := u2x0 h.g25.c2246 b281
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  exact u5x5 (d9916 v h) b60 (neg2 b380) b12 b434 b433

theorem d18305 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 81 ∨ ¬ v 17 ∨ v 339 ∨ v 291 ∨ ¬ v 173 ∨ v 21 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b257 : v 257 := u8x3 (d18302 v h) b95 b81 (neg2 b17) b21 (neg2 b3) b252 b10
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d18306 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 8 ∨ v 81 ∨ ¬ v 93 ∨ ¬ v 13 ∨ v 19 ∨ ¬ v 3 ∨ v 31 ∨ v 252 ∨ v 217 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  exact u17x17 (d18259 v h) (neg2 b95) b23 (neg2 b3) b31 b1 b19 (neg2 b93) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 b444 (neg2 b6)

theorem d18307 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 78 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b85 : v 85 := u14x0 (d18280 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b31 : ¬ v 31 := u14x0 (d18290 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b3 : v 3 := u14x0 (d18299 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u18x0 (d18301 v h) b78 (neg2 b3) b153 (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b13 : v 13 := u15x0 (d18303 v h) b21 b19 (neg2 b3) b31 (neg2 b85) b20 b208 b79 (neg2 b58) b443 b5 b444 (neg2 b6) b10
  have b86 : ¬ v 86 := u19x0 (d18304 v h) b331 b283 b21 (neg2 b26) b19 b78 (neg2 b3) (neg2 b85) (neg2 b27) b20 (neg2 b102) b289 b337 (neg2 b58) b443 b444 (neg2 b6) b10
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u15x0 (d18305 v h) b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) b252 (neg2 b102) b289 b337 b443 b444 b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b16 : v 16 := u21x0 (d18306 v h) b8 b81 (neg2 b93) (neg2 b13) b19 (neg2 b3) b31 b252 b217 (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 b444 (neg2 b6) b10
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b359 : ¬ v 359 := u7x0 (d18254 v h) (neg2 b87) b608 b30 b31 (neg2 b101) (neg2 b58)
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b138 : v 138 := u4x3 (d10387 v h) (neg2 b68) b137 b136
  have b285 : ¬ v 285 := u2x0 h.g15.c1364 b96
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  exact u16x16 (d18239 v h) (neg2 b88) (neg2 b508) (neg2 b26) b333 b285 b291 b339 b331 b283 (neg2 b27) (neg2 b102) b289 b337 b411 b443 b444

theorem d18308 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 16 ∨ ¬ v 93 ∨ ¬ v 13 ∨ v 19 ∨ ¬ v 3 ∨ v 31 ∨ v 252 ∨ v 217 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b81 : v 81 := u21x2 (d18306 v h) b16 b8 (neg2 b93) (neg2 b13) b19 (neg2 b3) b31 b252 b217 (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 b444 (neg2 b6) b10
  exact u3x3 h.g7.c619 (neg2 b68) (neg2 b81) b33

theorem d18309 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 4 ∨ ¬ v 93 ∨ ¬ v 13 ∨ v 19 ∨ v 78 ∨ ¬ v 3 ∨ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b87 : ¬ v 87 := u2x1 h.g9.c814 (neg2 b152)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b35 : ¬ v 35 := u20x0 (d18308 v h) b16 (neg2 b93) (neg2 b13) b19 (neg2 b3) b31 b252 b217 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 b444 (neg2 b6) b10
  have b86 : ¬ v 86 := u9x3 (d17882 v h) b19 (neg2 b93) b35 (neg2 b102) b289 b337 b444 b443
  have b193 : v 193 := u10x1 (d18257 v h) b35 b19 (neg2 b93) (neg2 b102) b79 b289 b337 b443 b444
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b81 : v 81 := u6x0 (d9884 v h) (neg2 b72) b254 b10 b252 b253
  have b8 : ¬ v 8 := u20x0 (d18235 v h) (neg2 b3) (neg2 b24) b19 b253 b291 b339 (neg2 b173) (neg2 b93) (neg2 b27) b576 (neg2 b102) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  exact u9x9 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 (neg2 b85) b60

theorem d18310 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b3 : v 3 := u14x0 (d18299 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b31 : ¬ v 31 := u14x0 (d18290 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b85 : v 85 := u14x0 (d18280 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b19 : ¬ v 19 := u18x0 (d18301 v h) b78 (neg2 b3) b153 (neg2 b85) (neg2 b27) b20 b208 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b30 : v 30 := u15x0 (d18307 v h) b78 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b142 : ¬ v 142 := u2x0 h.g9.c787 b11
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : v 26 := u21x0 (d18309 v h) b4 (neg2 b93) (neg2 b13) b19 b78 (neg2 b3) b31 (neg2 b85) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b22 : ¬ v 22 := u4x1 h.g3.c319 (neg2 b18) (neg2 b26) (neg2 b30)
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b86 : ¬ v 86 := u19x0 (d18304 v h) b331 b283 b21 (neg2 b26) b19 b78 (neg2 b3) (neg2 b85) (neg2 b27) b20 (neg2 b102) b289 b337 (neg2 b58) b443 b444 (neg2 b6) b10
  have b92 : v 92 := u2x1 h.g9.c788 (neg2 b143)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b8 : v 8 := u11x8 (d13885 v h) b80 b222 b217 (neg2 b73) (neg2 b72) b218 b20 (neg2 b3) (neg2 b17) b223
  exact u20x20 (d18235 v h) (neg2 b8) (neg2 b3) (neg2 b24) b19 b253 b291 b339 (neg2 b173) (neg2 b93) (neg2 b27) b576 (neg2 b102) b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b6) b10

theorem d18311 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 223 ∨ ¬ v 19 ∨ ¬ v 78 ∨ v 25 ∨ v 31 ∨ v 252 ∨ v 217 ∨ ¬ v 27 ∨ v 179 ∨ v 20 ∨ v 194 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  have b364 : ¬ v 364 := u3x0 h.g22.c1974 (neg2 b101) b31
  have b316 : ¬ v 316 := u3x0 h.g18.c1602 (neg2 b101) b31
  have b548 : ¬ v 548 := u3x0 h.g32.c2764 (neg2 b62) b20
  have b579 : ¬ v 579 := u2x0 h.g35.c3083 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b8 : v 8 := u12x2 (d18272 v h) (neg2 b24) b217 b361 b313 (neg2 b19) b580 b364 b316 (neg2 b86) b579 (neg2 b6)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b38 : ¬ v 38 := u13x1 (d18269 v h) (neg2 b8) b13 b31 b25 b30 (neg2 b78) (neg2 b86) (neg2 b27) b548 (neg2 b101) (neg2 b58) (neg2 b6)
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c969 (neg2 b193) (neg2 b95)

theorem d18312 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 13 ∨ v 223 ∨ v 218 ∨ ¬ v 19 ∨ ¬ v 78 ∨ v 280 ∨ v 328 ∨ ¬ v 3 ∨ v 252 ∨ v 217 ∨ v 20 ∨ ¬ v 58 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b276 : ¬ v 276 := u1x0 (d17284 v h) 
  have b324 : ¬ v 324 := u1x0 (d17294 v h) 
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b8 : v 8 := u6x4 (d9861 v h) (neg2 b78) (neg2 b72) b218 b219 b217
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b1 : ¬ v 1 := u4x0 h.g0.c6 (neg2 b13) (neg2 b3) (neg2 b14)
  have b327 : ¬ v 327 := u3x0 h.g19.c1696 (neg2 b95) b33
  have b279 : ¬ v 279 := u3x0 h.g15.c1324 (neg2 b95) b33
  have b277 : ¬ v 277 := u3x0 h.g15.c1306 (neg2 b58) b1
  have b325 : ¬ v 325 := u3x0 h.g19.c1678 (neg2 b58) b1
  have b275 : ¬ v 275 := u7x6 (d10009 v h) b17 (neg2 b86) b280 b277 b276 b279
  have b323 : ¬ v 323 := u7x6 (d10065 v h) b17 (neg2 b86) b328 b325 b324 b327
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  exact u3x3 (d9261 v h) (neg2 b58) b375 b374

theorem d18313 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 173 ∨ v 192 ∨ ¬ v 13 ∨ v 223 ∨ v 17 ∨ ¬ v 19 ∨ ¬ v 78 ∨ v 25 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 243 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b301 : ¬ v 301 := u3x0 h.g17.c1487 (neg2 b78) b10
  have b349 : ¬ v 349 := u3x0 h.g21.c1859 (neg2 b78) b10
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b39 : v 39 := u2x1 h.g11.c970 (neg2 b193)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b37 : ¬ v 37 := u4x2 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b39)
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b508 : v 508 := u11x2 (d14848 v h) b10 b304 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b608 : ¬ v 608 := u2x0 h.g38.c3394 b66
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b1 : v 1 := u12x5 (d17814 v h) b280 (neg2 b87) b279 b327 b25 b243 b5 (neg2 b29) (neg2 b27) (neg2 b58) b59
  have b33 : v 33 := u9x2 (d10541 v h) b17 (neg2 b323) (neg2 b102) (neg2 b93) b612 b24 b575 b576
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d18314 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 78 ∨ ¬ v 3 ∨ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 179 ∨ v 20 ∨ v 243 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b223 : ¬ v 223 := u2x0 h.g12.c1092 b94
  have b13 : v 13 := u19x0 (d18311 v h) b223 (neg2 b19) (neg2 b78) b25 b31 b252 b217 (neg2 b27) b179 b20 b194 (neg2 b101) b79 (neg2 b58) b5 (neg2 b29) (neg2 b6) (neg2 b9)
  have b86 : ¬ v 86 := u15x0 (d18312 v h) (neg2 b13) b223 b218 (neg2 b19) (neg2 b78) b280 b328 (neg2 b3) b252 b217 b20 (neg2 b58) (neg2 b6) b10
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b192 : ¬ v 192 := u2x0 h.g11.c965 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b35 : v 35 := u21x0 (d18313 v h) (neg2 b173) b192 (neg2 b13) b223 b17 (neg2 b19) (neg2 b78) b25 (neg2 b85) (neg2 b27) b20 b243 (neg2 b101) b79 (neg2 b58) b59 b5 (neg2 b29) (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b508 : v 508 := u9x3 (d15039 v h) b8 b10 (neg2 b379) b4 (neg2 b62) b507 (neg2 b85) b60
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b323 : ¬ v 323 := u9x1 (d10541 v h) b17 b33 (neg2 b102) (neg2 b93) b612 b24 b575 b576
  have b375 : v 375 := u9x0 (d17736 v h) b24 (neg2 b101) (neg2 b93) b608 b25 b17 b576 (neg2 b58)
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d18315 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 26 ∨ v 19 ∨ ¬ v 3 ∨ v 31 ∨ ¬ v 85 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b93 : ¬ v 93 := u13x4 (d18250 v h) b13 (neg2 b3) b31 b19 b20 b208 b79 (neg2 b58) b443 b5 b444 (neg2 b6)
  have b21 : v 21 := u15x1 (d18303 v h) b13 b19 (neg2 b3) b31 (neg2 b85) b20 b208 b79 (neg2 b58) b443 b5 b444 (neg2 b6) b10
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b283 : ¬ v 283 := u3x0 h.g15.c1351 (neg2 b58) b2
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b137 : v 137 := u4x1 (d15548 v h) b2 (neg2 b58) b138
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b87 : ¬ v 87 := u3x1 h.g8.c763 (neg2 b137) b26
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b8 : v 8 := u9x2 (d13633 v h) b87 b94 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b253 : v 253 := u10x4 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b252 b217 b20 (neg2 b68) b10
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  exact u9x9 (d18265 v h) b35 (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444

theorem d18316 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 26 ∨ v 19 ∨ ¬ v 78 ∨ ¬ v 3 ∨ ¬ v 85 ∨ v 20 ∨ v 208 ∨ v 289 ∨ v 337 ∨ v 443 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b253 : v 253 := u10x4 (d18289 v h) b94 (neg2 b3) (neg2 b17) b222 b252 b217 b20 (neg2 b68) b10
  have b8 : v 8 := u10x1 (d13491 v h) b94 (neg2 b73) (neg2 b72) b80 b20 (neg2 b3) b217 (neg2 b17) b222
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  exact u9x9 (d18265 v h) b35 (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444

theorem d18317 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 94 ∨ ¬ v 17 ∨ v 339 ∨ v 291 ∨ ¬ v 173 ∨ v 26 ∨ ¬ v 3 ∨ v 153 ∨ v 252 ∨ v 217 ∨ v 20 ∨ v 208 ∨ v 289 ∨ v 337 ∨ v 443 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b222 : v 222 := u10x3 (d18289 v h) b94 (neg2 b3) (neg2 b17) b253 b252 b217 b20 (neg2 b68) b10
  have b87 : v 87 := u2x1 h.g12.c1089 (neg2 b222)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b92 : ¬ v 92 := u7x0 (d18252 v h) (neg2 b87) b4 b153 b26 b152 (neg2 b101)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b136 : v 136 := u5x3 (d10391 v h) (neg2 b74) b26 b137 b138
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b81 : ¬ v 81 := u5x0 (d9041 v h) (neg2 b68) (neg2 b136) (neg2 b17) (neg2 b18)
  exact u15x15 (d18305 v h) b35 b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) b252 (neg2 b102) b289 b337 b443 b444 b10

theorem d18318 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 19 ∨ ¬ v 78 ∨ ¬ v 3 ∨ v 31 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ v 208 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b591 : ¬ v 591 := u2x0 h.g36.c3207 (neg2 b58)
  have b587 : ¬ v 587 := u2x0 h.g36.c3165 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b13 : v 13 := u16x0 (d18315 v h) b26 b19 (neg2 b3) b31 (neg2 b85) b20 b208 b79 b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b86 : ¬ v 86 := u16x0 (d18316 v h) b26 b19 (neg2 b78) (neg2 b3) (neg2 b85) b20 b208 b289 b337 b443 (neg2 b68) b444 (neg2 b18) (neg2 b6) b10
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b94 : ¬ v 94 := u8x2 (d18108 v h) b26 b4 (neg2 b101) (neg2 b85) b331 b283 b411
  have b35 : v 35 := u20x0 (d18317 v h) b94 (neg2 b17) b339 b291 (neg2 b173) b26 (neg2 b3) b153 b252 b217 b20 b208 b289 b337 b443 (neg2 b68) b444 (neg2 b18) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b16 : v 16 := u20x1 (d18308 v h) (neg2 b35) (neg2 b93) (neg2 b13) b19 (neg2 b3) b31 b252 b217 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 b444 (neg2 b6) b10
  have b87 : v 87 := u9x0 (d13633 v h) b94 b8 b80 (neg2 b73) (neg2 b72) (neg2 b3) b20 (neg2 b17)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b152 : ¬ v 152 := u2x0 h.g9.c814 (neg2 b87)
  have b137 : ¬ v 137 := u3x0 h.g8.c763 (neg2 b87) b26
  have b92 : ¬ v 92 := u7x0 (d18252 v h) (neg2 b87) b4 b153 b26 b152 (neg2 b101)
  have b333 : v 333 := u10x0 (d18260 v h) (neg2 b87) b608 b283 b331 b31 b26 b152 (neg2 b101) b587
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b311 : v 311 := u4x0 (d10231 v h) (neg2 b97) b592 b591
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b445 : ¬ v 445 := u3x0 h.g26.c2314 (neg2 b311) b23
  have b610 : v 610 := u6x2 (d10266 v h) b31 (neg2 b311) b608 (neg2 b101) b607
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  exact u2x2 h.g38.c3411 (neg2 b610) b365

theorem d18319 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 331 ∨ v 4 ∨ v 21 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 78 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 27 ∨ v 20 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b17 : v 17 := u7x0 (d18278 v h) b19 (neg2 b86) b20 (neg2 b58) b443 b444
  have b508 : v 508 := u12x2 (d13453 v h) b20 b547 b443 b575 b21 b444 b19 (neg2 b86) b507 (neg2 b62) (neg2 b75)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b95 : v 95 := u8x0 (d18302 v h) b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10
  have b35 : v 35 := u9x0 (d18265 v h) (neg2 b95) b19 (neg2 b86) (neg2 b102) b289 b337 b443 b444
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b414 : v 414 := u7x4 (d12166 v h) (neg2 b78) b286 b4 b285 (neg2 b85) b282
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d18320 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 208 ∨ v 79 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ v 69 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b70 : ¬ v 70 := u2x0 (d18220 v h) b5
  have b378 : v 378 := u3x0 (d15835 v h) b70 b69
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b68 : v 68 := u4x1 (d10396 v h) (neg2 b62) b69 b70
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b59 : ¬ v 59 := u3x0 (d10458 v h) b69 b70
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b576 : ¬ v 576 := u3x0 h.g35.c3061 (neg2 b62) b20
  have b100 : ¬ v 100 := u5x0 (d10322 v h) b20 b208 b207 b206
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b27 : v 27 := u11x0 (d18231 v h) b20 b208 b79 b5 (neg2 b29) b444 b69 (neg2 b18) (neg2 b6) (neg2 b9)
  have b85 : v 85 := u14x0 (d18280 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b31 : ¬ v 31 := u14x0 (d18290 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b3 : v 3 := u14x0 (d18299 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b78 : v 78 := u14x0 (d18310 v h) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b544 : ¬ v 544 := u2x0 h.g31.c2719 (neg2 b78)
  have b19 : ¬ v 19 := u18x0 (d18314 v h) (neg2 b78) (neg2 b3) b31 (neg2 b85) (neg2 b27) b179 b20 b243 (neg2 b101) b79 (neg2 b58) b59 b5 (neg2 b29) (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : v 26 := u18x0 (d18318 v h) b19 (neg2 b78) (neg2 b3) b31 (neg2 b85) (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b13 : v 13 := u15x0 (d18303 v h) b21 b19 (neg2 b3) b31 (neg2 b85) b20 b208 b79 (neg2 b58) b443 b5 b444 (neg2 b6) b10
  have b331 : ¬ v 331 := u3x0 h.g19.c1723 (neg2 b58) b2
  have b86 : ¬ v 86 := u18x0 (d18319 v h) b331 b4 b21 (neg2 b26) b19 (neg2 b78) (neg2 b3) (neg2 b85) (neg2 b27) b20 (neg2 b102) b289 b337 (neg2 b58) b443 b444 b10
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b508 : v 508 := u9x2 (d13753 v h) b575 b21 b576 b19 b443 b444 b507 (neg2 b93)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b35 : v 35 := u15x0 (d18305 v h) b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) b252 (neg2 b102) b289 b337 b443 b444 b10
  have b34 : ¬ v 34 := u4x2 h.g5.c428 (neg2 b26) (neg2 b27) (neg2 b35)
  have b16 : v 16 := u20x1 (d18308 v h) (neg2 b35) (neg2 b93) (neg2 b13) b19 (neg2 b3) b31 b252 b217 (neg2 b27) b20 b208 b79 b443 (neg2 b68) b59 b5 b444 (neg2 b6) b10
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b222 : v 222 := u6x5 (d9864 v h) b80 (neg2 b73) b224 b223 b20
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b22 : v 22 := u2x1 h.g12.c1091 (neg2 b222)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g3.c319 (neg2 b18) (neg2 b22) (neg2 b26)
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b355 : ¬ v 355 := u3x0 h.g21.c1904 (neg2 b78) b12
  have b307 : ¬ v 307 := u3x0 h.g17.c1532 (neg2 b78) b12
  have b358 : ¬ v 358 := u3x0 h.g21.c1928 (neg2 b101) b30
  have b310 : ¬ v 310 := u3x0 h.g17.c1556 (neg2 b101) b30
  have b138 : v 138 := u4x3 (d15548 v h) b2 b137 (neg2 b58)
  have b92 : ¬ v 92 := u10x0 (d14175 v h) b355 b307 b12 b310 b358 (neg2 b85) b543 b544 (neg2 b62)
  exact u2x2 h.g9.c767 (neg2 b138) b92

theorem d18321 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 259 ∨ v 257 ∨ v 258 ∨ ¬ v 39 ∨ v 142 ∨ v 34 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 58 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b37 : ¬ v 37 := u4x2 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b39)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b2 : v 2 := u6x4 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b142
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b508 : ¬ v 508 := u2x0 h.g29.c2552 (neg2 b81)
  exact u10x10 (d14012 v h) (neg2 b102) (neg2 b379) b508 b612 b34 b37 b10 b411 b507 b60

theorem d18322 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 19 ∨ v 78 ∨ v 27 ∨ ¬ v 20 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b87 : ¬ v 87 := u9x1 (d18217 v h) (neg2 b138) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b31 : ¬ v 31 := u13x0 (d18321 v h) b259 b257 b258 (neg2 b39) b142 b34 b144 (neg2 b102) (neg2 b58) (neg2 b29) (neg2 b18) (neg2 b9)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b26 : v 26 := u6x5 (d9817 v h) b78 (neg2 b74) b154 b153 b152
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b28 : ¬ v 28 := u4x3 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b26)
  have b608 : v 608 := u10x2 (d18055 v h) b23 b31 b576 (neg2 b101) b27 (neg2 b93) b444 (neg2 b58) b443
  exact u3x3 h.g38.c3399 (neg2 b608) (neg2 b62) b28

theorem d18327 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 17 ∨ v 60 ∨ v 8 ∨ v 3 ∨ ¬ v 20 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  have b41 : v 41 := u2x1 h.g25.c2204 (neg2 b417)
  have b44 : v 44 := u2x1 h.g25.c2226 (neg2 b425)
  exact u4x4 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d18329 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 612 ∨ ¬ v 85 ∨ v 4 ∨ v 8 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b329 : ¬ v 329 := u9x0 (d18051 v h) b16 b34 b612 b4 b544 (neg2 b102) (neg2 b85) b543
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b546 : v 546 := u6x2 (d10140 v h) (neg2 b281) b4 b544 b543 (neg2 b85)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b365 : ¬ v 365 := u3x1 h.g31.c2742 (neg2 b546) b16
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d18330 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ ¬ v 85 ∨ v 8 ∨ ¬ v 19 ∨ v 3 ∨ v 61 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b508 : v 508 := u9x3 (d15039 v h) b8 b10 (neg2 b379) b4 (neg2 b62) b507 (neg2 b85) b60
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b287 : v 287 := u8x0 (d14160 v h) (neg2 b380) (neg2 b382) (neg2 b12) (neg2 b16) b22 b61 b24
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  exact u10x10 (d17338 v h) b3 b60 b4 b50 (neg2 b68) (neg2 b323) b571 b543 b544 b572

theorem d18331 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 144 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b85 : v 85 := u16x0 (d18322 v h) (neg2 b19) b78 b27 (neg2 b20) b144 (neg2 b102) (neg2 b101) (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b60 : v 60 := u14x0 (d18330 v h) (neg2 b85) b8 (neg2 b19) b3 b61 b34 (neg2 b102) (neg2 b68) b59 b5 (neg2 b18) (neg2 b6) b10
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b17 : v 17 := u10x2 (d16480 v h) (neg2 b19) b444 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b60) (neg2 b18)
  have b508 : ¬ v 508 := u3x0 h.g29.c2554 (neg2 b60) b34
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  exact u7x7 (d17801 v h) b33 b5 b508 b444 b21 (neg2 b58) b443

theorem d18332 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 19 ∨ v 136 ∨ v 27 ∨ v 208 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b86 : ¬ v 86 := u12x3 (d5256 v h) b19 b339 b291 b444 b340 b292 b289 b337 b443 b336 b288
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b2 : v 2 := u6x4 (d9809 v h) (neg2 b58) (neg2 b57) b144 b143 b142
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  exact u5x5 (d10006 v h) (neg2 b100) b21 b243 b242 b241

theorem d18333 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 35 ∨ v 19 ∨ ¬ v 102 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b86 : ¬ v 86 := u9x3 (d18265 v h) b35 (neg2 b95) b19 (neg2 b102) b289 b337 b443 b444
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  exact u2x2 h.g11.c965 (neg2 b192) b86

theorem d18334 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 31 ∨ v 35 ∨ v 19 ∨ v 27 ∨ ¬ v 20 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b21 : ¬ v 21 := u4x1 h.g4.c355 (neg2 b20) (neg2 b36) (neg2 b37)
  have b39 : ¬ v 39 := u4x3 h.g5.c444 (neg2 b29) (neg2 b31) (neg2 b37)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  exact u10x10 (d18257 v h) b35 b193 b19 (neg2 b93) (neg2 b102) b79 b289 b337 b443 b444

theorem d18335 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 253 ∨ v 35 ∨ ¬ v 8 ∨ v 60 ∨ ¬ v 85 ∨ v 3 ∨ v 61 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 58 ∨ v 443 ∨ v 444 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b22 : ¬ v 22 := u4x3 h.g2.c188 (neg2 b8) (neg2 b12) (neg2 b20)
  have b38 : ¬ v 38 := u4x3 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b36)
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b287 : v 287 := u8x0 (d14160 v h) (neg2 b380) (neg2 b382) (neg2 b12) (neg2 b16) b22 b61 b24
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b353 : ¬ v 353 := u3x1 h.g39.c3458 (neg2 b614) b38
  have b445 : v 445 := u5x2 (d10349 v h) b24 (neg2 b365) b443 b444
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d18336 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 17 ∨ v 508 ∨ v 35 ∨ ¬ v 8 ∨ v 60 ∨ v 252 ∨ v 19 ∨ v 27 ∨ v 34 ∨ ¬ v 20 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b37 : ¬ v 37 := u14x0 (d18334 v h) (neg2 b31) b35 b19 b27 (neg2 b20) b243 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : ¬ v 15 := u4x1 h.g0.c81 (neg2 b9) (neg2 b29) (neg2 b32)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b24 : ¬ v 24 := u4x3 h.g2.c190 (neg2 b8) (neg2 b16) (neg2 b20)
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b576 : ¬ v 576 := u3x0 h.g35.c3064 (neg2 b66) b24
  have b548 : ¬ v 548 := u3x0 h.g32.c2767 (neg2 b66) b24
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b21 : v 21 := u11x6 (d13584 v h) (neg2 b377) b576 b548 b508 b444 b443 (neg2 b75) b507 b19 (neg2 b86)
  have b578 : v 578 := u11x2 (d17664 v h) b19 b548 b576 (neg2 b86) b17 b444 (neg2 b21) (neg2 b58) b443 b59
  exact u4x4 (d11251 v h) b17 (neg2 b445) (neg2 b578) (neg2 b58)

theorem d18337 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 26 ∨ ¬ v 85 ∨ v 19 ∨ v 78 ∨ v 3 ∨ v 27 ∨ v 34 ∨ ¬ v 20 ∨ v 189 ∨ v 154 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b508 : ¬ v 508 := u14x0 (d18335 v h) b253 b35 (neg2 b8) b60 (neg2 b85) b3 b61 (neg2 b20) (neg2 b102) (neg2 b58) b443 b444 b10
  have b33 : v 33 := u6x5 (d15407 v h) b3 b508 (neg2 b58) b60 b10
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b31 : ¬ v 31 := u20x0 (d18336 v h) b17 b508 b35 (neg2 b8) b60 b252 b19 b27 b34 (neg2 b20) b243 b79 (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b9)
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b188 : ¬ v 188 := u2x0 h.g11.c956 b31
  have b65 : ¬ v 65 := u3x1 h.g28.c2432 (neg2 b476) b31
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b576 : ¬ v 576 := u2x0 h.g35.c3056 b65
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b86 : v 86 := u2x1 h.g11.c951 (neg2 b187)
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b7 : ¬ v 7 := u4x0 h.g0.c47 (neg2 b9) (neg2 b20) (neg2 b21)
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b548 : v 548 := u10x1 (d17673 v h) b19 (neg2 b86) b7 b17 b444 (neg2 b21) (neg2 b58) b59 (neg2 b378)
  have b24 : ¬ v 24 := u4x3 h.g0.c53 (neg2 b9) (neg2 b15) (neg2 b21)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  exact u3x3 h.g32.c2767 (neg2 b548) (neg2 b66) b24

theorem d18338 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 608 ∨ v 4 ∨ ¬ v 16 ∨ v 544 ∨ v 26 ∨ ¬ v 85 ∨ v 3 ∨ ¬ v 101 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b610 : ¬ v 610 := u3x0 h.g38.c3413 (neg2 b329) b26
  have b546 : ¬ v 546 := u3x0 h.g31.c2737 (neg2 b329) b4
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b305 : v 305 := u5x0 (d10135 v h) b546 b544 b543 (neg2 b85)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b401 : ¬ v 401 := u2x0 h.g24.c2121 (neg2 b305)
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  exact u6x6 (d8298 v h) b323 b401 (neg2 b12) b409 (neg2 b16) (neg2 b68)

theorem d18340 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 612 ∨ ¬ v 16 ∨ ¬ v 12 ∨ v 8 ∨ v 60 ∨ v 3 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 68 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b329 : v 329 := u7x0 (d18327 v h) (neg2 b17) b60 b8 b3 (neg2 b20) (neg2 b378)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b281 : ¬ v 281 := u5x0 (d10278 v h) b34 b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b401 : ¬ v 401 := u2x0 h.g24.c2120 b275
  have b323 : ¬ v 323 := u4x3 (d10605 v h) b3 b413 b60
  exact u6x6 (d8298 v h) b323 b401 (neg2 b12) b409 (neg2 b16) (neg2 b68)

theorem d18341 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 4 ∨ v 544 ∨ v 60 ∨ ¬ v 85 ∨ v 3 ∨ v 543 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d18342 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 17 ∨ ¬ v 63 ∨ v 19 ∨ v 27 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  exact u6x6 (d18236 v h) b17 b19 (neg2 b93) b576 (neg2 b58) b444

theorem d18343 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 16 ∨ ¬ v 12 ∨ v 8 ∨ v 60 ∨ v 19 ∨ v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 243 ∨ v 79 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b17 : ¬ v 17 := u12x0 (d18340 v h) b612 (neg2 b16) (neg2 b12) b8 b60 b3 b34 (neg2 b20) (neg2 b102) (neg2 b68) (neg2 b378)
  have b21 : v 21 := u12x0 (d18342 v h) b17 (neg2 b63) b19 b27 b243 b79 (neg2 b58) b5 (neg2 b29) b444 (neg2 b9)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u8x8 (d16262 v h) b275 (neg2 b20) (neg2 b21) (neg2 b63) b393 (neg2 b68) (neg2 b376) (neg2 b18)

theorem d18344 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 8 ∨ v 60 ∨ ¬ v 85 ∨ v 19 ∨ v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 243 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b61 : ¬ v 61 := u3x1 h.g27.c2429 (neg2 b476) b27
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b543 : ¬ v 543 := u2x0 h.g31.c2704 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b508 : ¬ v 508 := u18x0 (d18343 v h) (neg2 b16) (neg2 b12) b8 b60 b19 b3 b27 (neg2 b20) b243 b79 (neg2 b68) (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b4 : v 4 := u9x4 (d15039 v h) b8 b10 (neg2 b379) b508 (neg2 b62) b507 (neg2 b85) b60
  have b22 : ¬ v 22 := u4x3 h.g2.c179 (neg2 b4) (neg2 b12) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b287 : v 287 := u8x0 (d14160 v h) (neg2 b380) (neg2 b382) (neg2 b12) (neg2 b16) b22 b61 b24
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b335 : ¬ v 335 := u2x1 h.g23.c2091 (neg2 b390)
  have b323 : v 323 := u2x1 h.g23.c2090 (neg2 b390)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b546 : ¬ v 546 := u3x0 h.g31.c2736 (neg2 b323) b3
  have b305 : ¬ v 305 := u3x1 h.g26.c2313 (neg2 b445) b22
  exact u5x5 (d10135 v h) b305 b546 b544 b543 (neg2 b85)

theorem d18345 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 19 ∨ v 27 ∨ ¬ v 101 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b86 : ¬ v 86 := u11x10 (d13563 v h) b27 (neg2 b101) (neg2 b94) b337 b289 b443 b444 b336 b288 b19
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  exact u2x2 h.g11.c951 (neg2 b187) b86

theorem d18346 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 218 ∨ ¬ v 85 ∨ v 19 ∨ v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 189 ∨ v 154 ∨ v 243 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b8 : ¬ v 8 := u21x0 (d18337 v h) b26 (neg2 b85) b19 b78 b3 b27 b34 (neg2 b20) b189 b154 b243 b79 (neg2 b58) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b16 : ¬ v 16 := u18x0 (d18344 v h) b8 b60 (neg2 b85) b19 b3 b27 (neg2 b20) b243 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  exact u2x2 h.g12.c1083 (neg2 b219) b16

theorem d18347 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b19 : ¬ v 19 := u16x0 (d18331 v h) b3 b27 (neg2 b20) b144 (neg2 b102) (neg2 b101) (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b85 : v 85 := u13x0 (d18332 v h) b19 b136 b27 b208 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b94 : ¬ v 94 := u9x0 (d18345 v h) b19 b27 (neg2 b101) b79 b289 b337 b443 b444
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b26 : v 26 := u20x0 (d18346 v h) b218 (neg2 b85) b19 b3 b27 (neg2 b20) b189 b154 b243 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c318 (neg2 b18) (neg2 b26) (neg2 b29)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b86 : ¬ v 86 := u9x4 (d17888 v h) b19 b292 b340 (neg2 b93) b289 b337 b444 b443
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d18348 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 219 ∨ ¬ v 78 ∨ v 8 ∨ v 27 ∨ ¬ v 101 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b87 : ¬ v 87 := u9x1 (d18217 v h) (neg2 b138) (neg2 b58) b443 b27 (neg2 b101) b5 b444 (neg2 b18)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  exact u6x6 (d9861 v h) (neg2 b78) (neg2 b72) b218 b219 b8 b217

theorem d18349 (v : Nat → Prop) (h : Inputs v) : v 576 ∨ ¬ v 93 ∨ ¬ v 2 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : ¬ v 576 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b275 : v 275 := u12x0 (d13155 v h) (neg2 b377) b59 b373 (neg2 b378) b5 (neg2 b20) b17 b7 (neg2 b93) b576 b444
  have b578 : v 578 := u5x3 (d10482 v h) (neg2 b275) b17 b576 (neg2 b93)
  have b323 : ¬ v 323 := u4x2 (d15634 v h) b17 (neg2 b275) b444
  have b23 : v 23 := u6x1 (d17660 v h) (neg2 b578) b17 b444 (neg2 b58) b443
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  exact u7x7 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b323 b59

theorem d18350 (v : Nat → Prop) (h : Inputs v) : v 138 ∨ v 26 ∨ ¬ v 78 ∨ v 137 ∨ v 60 ∨ v 17 ∨ v 35 ∨ ¬ v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 243 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : ¬ v 138 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b380 : v 380 := u2x0 h.g30.c2654 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b136 : v 136 := u5x3 (d10391 v h) (neg2 b74) b26 b137 b138
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b279 : ¬ v 279 := u3x0 h.g15.c1322 (neg2 b93) b17
  have b327 : ¬ v 327 := u3x0 h.g19.c1694 (neg2 b93) b17
  have b576 : v 576 := u11x0 (d18349 v h) (neg2 b93) (neg2 b2) b17 (neg2 b20) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c923 (neg2 b177)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b548 : ¬ v 548 := u2x0 h.g32.c2759 b64
  have b40 : ¬ v 40 := u4x3 h.g4.c358 (neg2 b20) (neg2 b24) (neg2 b36)
  have b212 : v 212 := u8x7 (d14226 v h) (neg2 b2) b213 (neg2 b24) (neg2 b18) (neg2 b20) (neg2 b57) b80
  have b434 : ¬ v 434 := u8x0 (d17927 v h) (neg2 b86) b508 b34 b548 b547 b507 b21
  have b433 : ¬ v 433 := u8x0 (d17839 v h) b34 (neg2 b86) b508 b548 b21 b547 b507
  have b39 : v 39 := u7x2 (d5237 v h) (neg2 b65) b444 (neg2 b102) (neg2 b78) b35 b40
  have b87 : v 87 := u2x1 h.g12.c1061 (neg2 b212)
  have b12 : v 12 := u5x2 (d9916 v h) b60 (neg2 b380) b434 b433
  have b25 : ¬ v 25 := u4x0 h.g5.c426 (neg2 b31) (neg2 b33) (neg2 b39)
  have b1 : ¬ v 1 := u4x0 h.g0.c5 (neg2 b11) (neg2 b3) (neg2 b12)
  have b328 : ¬ v 328 := u3x0 h.g19.c1702 (neg2 b101) b25
  have b280 : ¬ v 280 := u3x0 h.g15.c1330 (neg2 b101) b25
  exact u8x8 (d17730 v h) (neg2 b87) b327 b279 b280 b25 b328 b1 (neg2 b58)

theorem d18351 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 259 ∨ v 257 ∨ v 258 ∨ v 17 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b275 : ¬ v 275 := u4x1 (d15634 v h) b17 (neg2 b323) b444
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u8x8 (d16262 v h) b275 (neg2 b20) (neg2 b21) (neg2 b63) b393 (neg2 b68) (neg2 b376) (neg2 b18)

theorem d18352 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 78 ∨ v 60 ∨ v 17 ∨ ¬ v 19 ∨ v 27 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b572 : ¬ v 572 := u3x0 h.g34.c3020 (neg2 b62) b8
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b219 : v 219 := u11x1 (d18348 v h) (neg2 b138) (neg2 b78) b8 b27 (neg2 b101) (neg2 b58) b443 b5 b444 (neg2 b18)
  have b347 : ¬ v 347 := u8x0 (d13685 v h) b10 b4 b572 (neg2 b92) b571 b411 b60
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b508 : ¬ v 508 := u9x0 (d18351 v h) b259 b257 b258 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b429 : ¬ v 429 := u2x0 h.g25.c2236 (neg2 b299)
  have b574 : v 574 := u6x2 (d10195 v h) b10 (neg2 b299) b572 b571 (neg2 b92)
  have b430 : v 430 := u5x3 (d9912 v h) b60 (neg2 b379) b10 b429
  have b329 : ¬ v 329 := u3x1 h.g34.c3034 (neg2 b574) b4
  exact u2x2 h.g25.c2238 (neg2 b430) b329

theorem d18353 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 19 ∨ ¬ v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 243 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b60 : ¬ v 60 := u10x8 (d16480 v h) (neg2 b19) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b18)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : v 78 := u16x2 (d18322 v h) b85 (neg2 b19) b27 (neg2 b20) b144 (neg2 b102) (neg2 b101) (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b138 : ¬ v 138 := u16x0 (d18352 v h) (neg2 b78) b60 b17 (neg2 b19) b27 (neg2 b20) (neg2 b102) (neg2 b101) b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b6) b10
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b26 : v 26 := u21x1 (d18350 v h) b138 (neg2 b78) b137 b60 b17 b35 (neg2 b3) b27 (neg2 b20) b243 (neg2 b101) b79 (neg2 b58) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  exact u4x4 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26) (neg2 b29)

theorem d18354 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 136 ∨ v 35 ∨ v 34 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b172 : ¬ v 172 := u3x0 h.g10.c902 (neg2 b88) b35
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  exact u11x11 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444

theorem d18355 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 508 ∨ ¬ v 85 ∨ ¬ v 19 ∨ v 27 ∨ ¬ v 20 ∨ v 243 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 58 ∨ v 5 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b258 : v 258 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b93 : ¬ v 93 := u2x1 h.g14.c1231 (neg2 b258)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b100 : v 100 := u8x2 (d17778 v h) b93 b79 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b39 : ¬ v 39 := u4x3 h.g4.c357 (neg2 b20) (neg2 b23) (neg2 b36)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b65 : ¬ v 65 := u3x1 h.g29.c2558 (neg2 b508) b39
  have b13 : ¬ v 13 := u4x1 h.g0.c52 (neg2 b9) (neg2 b21) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g4.c332 (neg2 b21) (neg2 b23) (neg2 b29)
  have b584 : ¬ v 584 := u2x0 h.g36.c3138 b65
  have b313 : ¬ v 313 := u3x0 h.g18.c1577 (neg2 b58) b13
  have b361 : ¬ v 361 := u3x0 h.g22.c1949 (neg2 b58) b13
  exact u9x9 (d17913 v h) b31 b584 b361 b313 (neg2 b85) b14 (neg2 b101) (neg2 b95) b583

theorem d18356 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 3 ∨ v 27 ∨ ¬ v 20 ∨ v 243 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b60 : ¬ v 60 := u10x8 (d16480 v h) (neg2 b19) b444 b17 (neg2 b20) (neg2 b376) (neg2 b377) (neg2 b378) b59 (neg2 b18)
  have b85 : v 85 := u17x0 (d18353 v h) (neg2 b19) (neg2 b3) b27 (neg2 b20) b243 (neg2 b101) b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : v 508 := u9x3 (d15039 v h) b8 b10 (neg2 b379) b4 (neg2 b62) b507 (neg2 b85) b60
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : ¬ v 258 := u14x0 (d18355 v h) (neg2 b508) (neg2 b85) (neg2 b19) b27 (neg2 b20) b243 (neg2 b101) b79 (neg2 b58) b5 (neg2 b29) (neg2 b6) (neg2 b9)
  have b257 : v 257 := u9x2 (d18351 v h) (neg2 b508) b259 b258 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b137 : ¬ v 137 := u3x0 h.g8.c764 (neg2 b88) b34
  have b136 : v 136 := u10x1 (d18354 v h) (neg2 b88) b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b78 : v 78 := u2x1 h.g8.c752 (neg2 b136)
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b138 : ¬ v 138 := u16x0 (d18352 v h) (neg2 b78) b60 b17 (neg2 b19) b27 (neg2 b20) (neg2 b102) (neg2 b101) b443 (neg2 b68) b5 b444 (neg2 b18) (neg2 b6) b10
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  exact u21x21 (d18350 v h) b138 b26 (neg2 b78) b137 b60 b17 b35 (neg2 b3) b27 (neg2 b20) b243 (neg2 b101) b79 (neg2 b58) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)

theorem d18357 (v : Nat → Prop) (h : Inputs v) : v 100 ∨ v 19 ∨ v 292 ∨ v 340 ∨ v 27 ∨ v 189 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : ¬ v 100 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b93 : v 93 := u8x0 (d17778 v h) b79 b100 b27 b5 (neg2 b29) (neg2 b58) (neg2 b9)
  have b86 : ¬ v 86 := u9x4 (d17888 v h) b19 b292 b340 (neg2 b93) b289 b337 b444 b443
  have b177 : ¬ v 177 := u2x0 h.g10.c923 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b188 : v 188 := u6x3 (d9841 v h) b79 (neg2 b74) b189 b187 b27
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b31 : v 31 := u2x1 h.g11.c956 (neg2 b188)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d18358 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 60 ∨ ¬ v 323 ∨ v 2 ∨ ¬ v 3 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 379 ∨ v 373 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b35 : ¬ v 35 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b36)
  have b17 : ¬ v 17 := u4x2 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b20)
  have b508 : v 508 := u7x1 (d15182 v h) b2 (neg2 b379) b60 b10 b33 b373
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b287 : ¬ v 287 := u5x1 (d10273 v h) b35 b614 b612 (neg2 b102)
  exact u2x2 h.g26.c2308 (neg2 b445) b287

theorem d18359 (v : Nat → Prop) (h : Inputs v) : v 275 ∨ ¬ v 63 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 68 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : ¬ v 275 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u8x8 (d16262 v h) b275 (neg2 b20) (neg2 b21) (neg2 b63) b393 (neg2 b68) (neg2 b376) (neg2 b18)

theorem d18360 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 68 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b275 : v 275 := u6x0 (d18359 v h) (neg2 b63) (neg2 b21) (neg2 b20) (neg2 b68) (neg2 b18)
  have b17 : v 17 := u4x0 (d15634 v h) (neg2 b275) (neg2 b323) b444
  have b33 : v 33 := u6x5 (d15352 v h) (neg2 b323) b584 (neg2 b275) b612 (neg2 b75)
  exact u4x4 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d18361 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b80 : ¬ v 80 := u1x0 (d17276 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b340 : ¬ v 340 := u3x0 h.g20.c1792 (neg2 b101) b27
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b3 : v 3 := u14x0 (d18347 v h) b27 (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b19 : ¬ v 19 := u16x0 (d18356 v h) (neg2 b3) b27 (neg2 b20) b243 (neg2 b101) b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b94 : ¬ v 94 := u9x0 (d18345 v h) b19 b27 (neg2 b101) b79 b289 b337 b443 b444
  have b218 : ¬ v 218 := u2x0 h.g12.c1078 b94
  have b100 : v 100 := u13x0 (d18357 v h) b19 b292 b340 b27 b189 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b9)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b136 : ¬ v 136 := u3x0 h.g8.c754 (neg2 b58) b2
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b85 : v 85 := u13x0 (d18332 v h) b19 b136 b27 b208 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b8 : ¬ v 8 := u12x0 (d18358 v h) b60 (neg2 b323) b2 (neg2 b3) (neg2 b20) (neg2 b102) (neg2 b379) b373 b444 (neg2 b6) b10
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b508 : ¬ v 508 := u6x0 (d18360 v h) (neg2 b21) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b4 : v 4 := u9x4 (d15039 v h) b8 b10 (neg2 b379) b508 (neg2 b62) b507 (neg2 b85) b60
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b17 : ¬ v 17 := u4x2 h.g2.c169 (neg2 b3) (neg2 b4) (neg2 b18)
  have b24 : ¬ v 24 := u4x3 h.g2.c181 (neg2 b4) (neg2 b16) (neg2 b18)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b578 : ¬ v 578 := u9x0 (d17672 v h) (neg2 b20) b17 b444 (neg2 b21) (neg2 b58) b443 b59 (neg2 b9)
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2777 (neg2 b323) b17
  have b576 : ¬ v 576 := u3x0 h.g35.c3064 (neg2 b66) b24
  have b548 : ¬ v 548 := u3x0 h.g32.c2767 (neg2 b66) b24
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  exact u9x9 (d10629 v h) (neg2 b287) b576 b575 b550 b578 b19 (neg2 b75) b548 b547

theorem d18362 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 257 ∨ v 78 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 208 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b24 : ¬ v 24 := u19x1 (d18245 v h) (neg2 b138) (neg2 b19) b26 b21 b85 (neg2 b27) b208 b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  exact u13x13 (d18321 v h) (neg2 b31) b259 b257 b258 (neg2 b39) b142 b34 b144 (neg2 b102) (neg2 b58) (neg2 b29) (neg2 b18) (neg2 b9)

theorem d18363 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 8 ∨ v 35 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 208 ∨ v 443 ∨ ¬ v 68 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b85 : v 85 := u16x0 (d18362 v h) b257 b78 (neg2 b19) (neg2 b27) b34 b208 b289 b337 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : v 508 := u9x3 (d15039 v h) b8 b10 (neg2 b379) b4 (neg2 b62) b507 (neg2 b85) b60
  have b61 : v 61 := u14x5 (d18330 v h) b60 (neg2 b85) b8 (neg2 b19) b3 b34 (neg2 b102) (neg2 b68) b59 b5 (neg2 b18) (neg2 b6) b10
  exact u3x3 h.g29.c2555 (neg2 b508) (neg2 b61) b35

theorem d18364 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ v 35 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 208 ∨ v 289 ∨ v 337 ∨ ¬ v 58 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b257 : v 257 := u16x1 (d18362 v h) b85 b78 (neg2 b19) (neg2 b27) b34 b208 b289 b337 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  exact u2x2 h.g14.c1227 (neg2 b257) b88

theorem d18365 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ v 85 ∨ ¬ v 508 ∨ v 17 ∨ ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 208 ∨ v 289 ∨ v 337 ∨ v 443 ∨ ¬ v 68 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b24 : ¬ v 24 := u19x1 (d18245 v h) (neg2 b138) (neg2 b19) b26 b21 b85 (neg2 b27) b208 b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  exact u9x9 (d18351 v h) (neg2 b508) b259 b257 b258 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)

theorem d18366 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 584 ∨ v 22 ∨ ¬ v 86 ∨ ¬ v 78 ∨ v 548 ∨ v 608 ∨ v 26 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 34 ∨ ¬ v 101 ∨ v 583 ∨ v 547 ∨ v 443 ∨ v 444 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b253 : v 253 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b23 : ¬ v 23 := u4x3 h.g2.c185 (neg2 b6) (neg2 b14) (neg2 b19)
  have b311 : ¬ v 311 := u8x0 (d18253 v h) (neg2 b86) b22 b23 b548 b547 b443 b444
  have b586 : v 586 := u5x1 (d10215 v h) b311 (neg2 b95) b584 b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b329 : ¬ v 329 := u3x1 h.g36.c3157 (neg2 b586) b34
  have b610 : ¬ v 610 := u3x0 h.g38.c3418 (neg2 b359) b31
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u6x6 (d4425 v h) (neg2 b78) b26 b608 b414 b610 (neg2 b101)

theorem d18367 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 508 ∨ ¬ v 19 ∨ ¬ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b27 : v 27 := u13x0 (d18361 v h) (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b3 : v 3 := u16x0 (d18363 v h) b8 b35 (neg2 b19) (neg2 b27) b34 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b583 : ¬ v 583 := u2x0 h.g35.c3124 (neg2 b58)
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b78 : v 78 := u16x0 (d18364 v h) b85 b35 (neg2 b19) (neg2 b27) b34 b208 b289 b337 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b136 : v 136 := u17x0 (d18365 v h) b85 (neg2 b508) b17 (neg2 b19) (neg2 b27) (neg2 b20) b208 b289 b337 b443 (neg2 b68) (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b93 : ¬ v 93 := u11x1 (d18349 v h) b576 (neg2 b2) b17 (neg2 b20) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b193 : ¬ v 193 := u2x0 h.g11.c968 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u3x1 h.g10.c902 (neg2 b172) b35
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b37 : ¬ v 37 := u4x2 h.g1.c107 (neg2 b9) (neg2 b11) (neg2 b38)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b253 : ¬ v 253 := u17x0 (d18366 v h) b584 b22 (neg2 b86) (neg2 b78) b548 b608 b26 (neg2 b19) (neg2 b27) b34 (neg2 b101) b583 b547 b443 b444 (neg2 b6)
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : v 258 := u9x3 (d18351 v h) (neg2 b508) b259 b257 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b323 : v 323 := u7x5 (d10984 v h) (neg2 b58) b13 (neg2 b23) b7 (neg2 b20) b59
  have b610 : ¬ v 610 := u3x0 h.g38.c3412 (neg2 b323) b25
  have b445 : v 445 := u4x2 (d10440 v h) b17 (neg2 b323) b444
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  exact u3x3 h.g26.c2315 (neg2 b445) (neg2 b317) b24

theorem d18368 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 259 ∨ ¬ v 508 ∨ v 17 ∨ v 179 ∨ ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 102 ∨ v 154 ∨ v 79 ∨ v 443 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b258 : v 258 := u9x3 (d18351 v h) (neg2 b508) b259 b257 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b93 : ¬ v 93 := u2x1 h.g14.c1231 (neg2 b258)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b153 : ¬ v 153 := u2x0 h.g9.c818 b31
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  exact u2x2 h.g9.c815 (neg2 b152) b30

theorem d18369 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 78 ∨ ¬ v 85 ∨ v 4 ∨ v 26 ∨ v 34 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b282 : ¬ v 282 := u1x0 (d17285 v h) 
  have b330 : ¬ v 330 := u1x0 (d17295 v h) 
  have b333 : ¬ v 333 := u3x0 h.g19.c1741 (neg2 b95) b34
  have b285 : ¬ v 285 := u3x0 h.g15.c1369 (neg2 b95) b34
  exact u9x9 (d14246 v h) (neg2 b101) (neg2 b78) b26 b4 (neg2 b85) b333 b285 b330 b282

theorem d18370 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 19 ∨ ¬ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b27 : v 27 := u13x0 (d18361 v h) (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b3 : v 3 := u16x0 (d18363 v h) b8 b35 (neg2 b19) (neg2 b27) b34 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : ¬ v 17 := u4x2 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b19)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b85 : v 85 := u15x0 (d18367 v h) (neg2 b508) (neg2 b19) (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b24 : ¬ v 24 := u4x3 h.g2.c186 (neg2 b6) (neg2 b16) (neg2 b19)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b78 : v 78 := u18x0 (d18368 v h) b259 (neg2 b508) b17 b179 (neg2 b19) (neg2 b27) (neg2 b20) (neg2 b102) b154 b79 b443 (neg2 b68) b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b95 : ¬ v 95 := u7x0 (d18369 v h) (neg2 b78) (neg2 b85) b4 b26 b34 (neg2 b101)
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b257 : v 257 := u9x2 (d18351 v h) (neg2 b508) b259 b258 b17 (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b136 : v 136 := u10x1 (d18354 v h) (neg2 b88) b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b2 : v 2 := u3x2 h.g8.c754 (neg2 b136) (neg2 b58)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  exact u11x11 (d18349 v h) b576 (neg2 b93) (neg2 b2) b17 (neg2 b20) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)

theorem d18371 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ ¬ v 78 ∨ ¬ v 33 ∨ v 85 ∨ v 508 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 208 ∨ v 289 ∨ v 337 ∨ v 507 ∨ v 411 ∨ ¬ v 377 ∨ v 443 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b24 : ¬ v 24 := u19x1 (d18245 v h) (neg2 b138) (neg2 b19) b26 b21 b85 (neg2 b27) b208 b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b254 : v 254 := u6x2 (d9885 v h) (neg2 b78) (neg2 b72) b10 b252 b253
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b612 : ¬ v 612 := u2x0 h.g39.c3436 (neg2 b81)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  exact u8x8 (d4989 v h) (neg2 b102) b35 b40 b612 b508 b443 (neg2 b377) b444

theorem d18372 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 508 ∨ ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 377 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b32 : ¬ v 32 := u4x3 h.g3.c326 (neg2 b19) (neg2 b24) (neg2 b27)
  have b612 : v 612 := u10x7 (d7191 v h) (neg2 b36) (neg2 b24) (neg2 b19) b443 (neg2 b20) b508 (neg2 b102) (neg2 b377) b444
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d18373 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 254 ∨ ¬ v 78 ∨ v 35 ∨ ¬ v 19 ∨ ¬ v 102 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b258 : v 258 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b95 : v 95 := u2x1 h.g14.c1230 (neg2 b258)
  have b14 : ¬ v 14 := u4x1 h.g2.c185 (neg2 b6) (neg2 b19) (neg2 b23)
  have b291 : ¬ v 291 := u3x0 h.g16.c1414 (neg2 b95) b35
  have b339 : ¬ v 339 := u3x0 h.g20.c1786 (neg2 b95) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b252 : v 252 := u6x4 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b253
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d18374 (v : Nat → Prop) (h : Inputs v) : v 254 ∨ v 259 ∨ v 81 ∨ ¬ v 78 ∨ v 21 ∨ v 35 ∨ ¬ v 19 ∨ ¬ v 102 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b254 : ¬ v 254 := fun z => rejected (Or.inl z)
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b258 : ¬ v 258 := u12x0 (d18373 v h) b254 (neg2 b78) b35 (neg2 b19) (neg2 b102) b289 b337 b443 b444 (neg2 b6) b10
  have b257 : v 257 := u6x4 (d9888 v h) b81 (neg2 b73) b259 b21 b258
  have b88 : v 88 := u2x1 h.g14.c1227 (neg2 b257)
  have b22 : v 22 := u2x1 h.g14.c1229 (neg2 b257)
  have b192 : ¬ v 192 := u2x0 h.g11.c966 (neg2 b88)
  have b12 : ¬ v 12 := u4x1 h.g2.c184 (neg2 b6) (neg2 b19) (neg2 b22)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b95 : ¬ v 95 := u2x1 h.g11.c969 (neg2 b193)
  have b253 : v 253 := u6x5 (d9885 v h) (neg2 b78) (neg2 b72) b254 b10 b252
  exact u2x2 h.g14.c1216 (neg2 b253) b95

theorem d18375 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 208 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b206 : ¬ v 206 := u1x0 (d17282 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b27 : v 27 := u13x0 (d18361 v h) (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b207 : ¬ v 207 := u3x0 (d17691 v h) b444 b443
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b35 : ¬ v 35 := u4x2 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c182 (neg2 b6) (neg2 b19) (neg2 b20)
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b3 : v 3 := u16x0 (d18363 v h) b8 b35 (neg2 b19) (neg2 b27) b34 b208 b443 (neg2 b68) b59 b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b508 : ¬ v 508 := u14x0 (d18370 v h) (neg2 b19) (neg2 b20) b208 b79 (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b85 : ¬ v 85 := u9x7 (d15039 v h) b8 b10 (neg2 b379) b508 b4 (neg2 b62) b507 b60
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b78 : v 78 := u16x0 (d18364 v h) b85 b35 (neg2 b19) (neg2 b27) b34 b208 b289 b337 (neg2 b58) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b136 : v 136 := u22x0 (d18371 v h) (neg2 b78) (neg2 b33) b85 b508 (neg2 b3) b35 (neg2 b19) (neg2 b27) b34 b208 b289 b337 b507 b411 (neg2 b377) b443 (neg2 b29) b444 (neg2 b18) (neg2 b6) b10
  have b81 : ¬ v 81 := u3x1 h.g8.c757 (neg2 b136) b34
  have b24 : ¬ v 24 := u9x0 (d18372 v h) b508 (neg2 b19) (neg2 b27) (neg2 b20) (neg2 b102) (neg2 b377) b443 b444
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b254 : v 254 := u15x0 (d18374 v h) b259 b81 (neg2 b78) b21 b35 (neg2 b19) (neg2 b102) b79 b289 b337 b443 b444 (neg2 b6) b10
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b32 : ¬ v 32 := u4x3 h.g2.c214 (neg2 b6) (neg2 b16) (neg2 b27)
  have b40 : ¬ v 40 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b33)
  have b66 : ¬ v 66 := u3x1 h.g28.c2433 (neg2 b476) b32
  have b612 : v 612 := u8x3 (d4989 v h) (neg2 b102) b35 b40 b508 b443 (neg2 b377) b444
  exact u2x2 h.g39.c3435 (neg2 b612) b66

theorem d18376 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 33 ∨ v 23 ∨ ¬ v 138 ∨ v 572 ∨ v 60 ∨ v 612 ∨ v 34 ∨ ¬ v 102 ∨ ¬ v 58 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b275 : ¬ v 275 := u6x0 (d14344 v h) b23 b572 (neg2 b138) b3 b60
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b375 : v 375 := u3x1 (d9261 v h) (neg2 b58) b374
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b614 : ¬ v 614 := u3x0 h.g39.c3453 (neg2 b323) b33
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u5x5 (d10278 v h) (neg2 b281) b34 b614 b612 (neg2 b102)

theorem d18377 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ v 576 ∨ v 572 ∨ v 60 ∨ v 612 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 102 ∨ v 154 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b571 : ¬ v 571 := u2x0 h.g34.c3001 (neg2 b58)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b23 : ¬ v 23 := u4x1 h.g4.c357 (neg2 b20) (neg2 b36) (neg2 b39)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b3 : v 3 := u10x0 (d18376 v h) b33 b23 (neg2 b138) b572 b60 b612 b34 (neg2 b102) (neg2 b58)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b414 : ¬ v 414 := u16x0 (d13700 v h) b443 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b572 b444 b576 b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b35 : v 35 := u17x8 (d13701 v h) b411 (neg2 b138) b34 b571 b4 (neg2 b3) b575 b19 b8 b444 b576 (neg2 b62) b612 (neg2 b102) (neg2 b17) (neg2 b93)
  have b413 : v 413 := u5x3 (d10422 v h) (neg2 b62) b8 b414 b411
  have b26 : v 26 := u10x6 (d14173 v h) b78 b152 b157 b154 b159 b34 (neg2 b27) (neg2 b35) (neg2 b62)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b614 : v 614 := u5x2 (d10278 v h) (neg2 b281) b34 b612 (neg2 b102)
  have b386 : v 386 := u5x3 (d9714 v h) b59 (neg2 b376) b385 b2
  have b323 : ¬ v 323 := u3x1 h.g39.c3453 (neg2 b614) b33
  exact u2x2 h.g23.c2079 (neg2 b386) b323

theorem d18378 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 576 ∨ v 21 ∨ v 60 ∨ v 81 ∨ v 19 ∨ v 334 ∨ v 286 ∨ v 34 ∨ ¬ v 58 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b285 : ¬ v 285 := u3x0 (d12426 v h) (neg2 b138) (neg2 b173)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b95 : ¬ v 95 := u3x1 h.g9.c771 (neg2 b138) b34
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b331 : ¬ v 331 := u3x0 h.g19.c1724 (neg2 b78) b4
  have b283 : ¬ v 283 := u3x0 h.g15.c1352 (neg2 b78) b4
  have b88 : ¬ v 88 := u11x0 (d14354 v h) b331 b283 (neg2 b62) b334 b286 b34 b333 b285 b411 b60
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  exact u8x8 (d18302 v h) b95 b81 (neg2 b17) b257 b21 (neg2 b3) b252 b10

theorem d18379 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 3 ∨ ¬ v 78 ∨ v 548 ∨ v 576 ∨ v 21 ∨ v 81 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 102 ∨ ¬ v 58 ∨ v 443 ∨ v 59 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b172 : ¬ v 172 := u20x6 (d18276 v h) b35 b81 b19 (neg2 b3) b21 (neg2 b78) (neg2 b27) b548 (neg2 b102) b289 b337 (neg2 b377) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b17 : v 17 := u6x0 (d18236 v h) b19 (neg2 b93) b576 (neg2 b58) b444
  have b88 : ¬ v 88 := u11x0 (d6238 v h) (neg2 b102) b339 b291 b289 b337 b443 b35 b336 b288 b444
  have b252 : v 252 := u15x8 (d18305 v h) b35 b81 (neg2 b17) b339 b291 (neg2 b173) b21 (neg2 b3) (neg2 b102) b289 b337 b443 b444 b10
  exact u2x2 h.g14.c1213 (neg2 b252) b88

theorem d18380 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ ¬ v 17 ∨ v 8 ∨ ¬ v 3 ∨ v 60 ∨ v 81 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 378 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : ¬ v 329 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b426 : ¬ v 426 := u2x0 h.g25.c2227 b329
  have b44 : ¬ v 44 := u9x6 (d15987 v h) b329 (neg2 b3) (neg2 b73) (neg2 b17) (neg2 b20) b81 (neg2 b58) b60
  have b425 : v 425 := u5x4 (d9909 v h) (neg2 b62) (neg2 b378) b8 b426
  exact u2x2 h.g25.c2226 (neg2 b425) b44

theorem d18382 (v : Nat → Prop) (h : Inputs v) : v 610 ∨ v 608 ∨ v 8 ∨ v 26 ∨ ¬ v 2 ∨ v 25 ∨ ¬ v 20 ∨ ¬ v 101 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b610 : ¬ v 610 := fun z => rejected (Or.inl z)
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b607 : ¬ v 607 := u2x0 h.g38.c3380 (neg2 b58)
  have b382 : v 382 := u2x0 h.g37.c3248 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b281 : ¬ v 281 := u6x0 (d10269 v h) b26 b610 b608 (neg2 b101) b607
  have b317 : v 317 := u5x0 (d10263 v h) b610 b608 (neg2 b101) b607
  have b375 : v 375 := u6x1 (d4432 v h) (neg2 b58) b608 b25 b610 (neg2 b101)
  have b425 : ¬ v 425 := u2x0 h.g25.c2224 b281
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b335 : ¬ v 335 := u3x1 h.g23.c2066 (neg2 b375) b5
  have b426 : v 426 := u5x3 (d9909 v h) (neg2 b62) (neg2 b378) b8 b425
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  exact u8x8 (d17527 v h) (neg2 b24) (neg2 b2) (neg2 b18) (neg2 b52) b409 b59 (neg2 b382) (neg2 b20)

theorem d18383 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 508 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 101 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b78 : v 78 := u18x0 (d18377 v h) b85 b576 b572 b60 b612 b19 (neg2 b27) (neg2 b20) (neg2 b102) b154 (neg2 b58) b443 b59 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b3 : v 3 := u3x2 h.g7.c616 (neg2 b68) (neg2 b78)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b138 : ¬ v 138 := u16x0 (d18378 v h) (neg2 b3) (neg2 b78) b576 b21 b60 b81 b19 b334 b286 b34 (neg2 b58) b444 (neg2 b18) (neg2 b6) b10
  have b2 : v 2 := u4x0 (d15548 v h) b137 (neg2 b58) b138
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b35 : v 35 := u18x0 (d18379 v h) (neg2 b3) (neg2 b78) b548 b576 b21 b81 b19 (neg2 b27) (neg2 b102) (neg2 b58) b443 b59 b5 (neg2 b29) b444 (neg2 b6) b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g5.c434 (neg2 b27) (neg2 b35) (neg2 b36)
  have b608 : ¬ v 608 := u3x0 h.g38.c3399 (neg2 b62) b28
  have b610 : v 610 := u14x0 (d18382 v h) b608 b8 b26 (neg2 b2) b25 (neg2 b20) (neg2 b101) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b323 : ¬ v 323 := u3x1 h.g38.c3412 (neg2 b610) b25
  have b329 : ¬ v 329 := u3x1 h.g38.c3413 (neg2 b610) b26
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  have b430 : ¬ v 430 := u2x0 h.g25.c2238 b329
  have b389 : v 389 := u5x4 (d9716 v h) b59 (neg2 b377) b390 b5
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b43 : v 43 := u2x1 h.g23.c2089 (neg2 b389)
  have b45 : v 45 := u2x1 h.g25.c2237 (neg2 b429)
  exact u4x4 h.g5.c463 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d18384 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 21 ∨ ¬ v 63 ∨ v 19 ∨ ¬ v 20 ∨ ¬ v 58 ∨ v 373 ∨ ¬ v 378 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b576 : ¬ v 576 := u3x0 h.g35.c3062 (neg2 b63) b21
  have b86 : ¬ v 86 := u12x1 (d16453 v h) (neg2 b63) b19 b444 b21 b17 (neg2 b20) (neg2 b58) b373 (neg2 b378) (neg2 b75) (neg2 b18)
  have b93 : ¬ v 93 := u6x2 (d18236 v h) b17 b19 b576 (neg2 b58) b444
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d18385 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 3 ∨ ¬ v 17 ∨ ¬ v 85 ∨ ¬ v 508 ∨ v 19 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 102 ∨ v 79 ∨ v 289 ∨ v 337 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 444 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b8 : ¬ v 8 := u14x3 (d18335 v h) (neg2 b508) b253 b35 b60 (neg2 b85) b3 b61 (neg2 b20) (neg2 b102) (neg2 b58) b443 b444 b10
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u12x2 (d18340 v h) (neg2 b17) b612 (neg2 b12) b8 b60 b3 b34 (neg2 b20) (neg2 b102) (neg2 b68) (neg2 b378)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d18386 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 85 ∨ ¬ v 508 ∨ v 19 ∨ ¬ v 27 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 102 ∨ v 154 ∨ v 79 ∨ v 289 ∨ v 337 ∨ ¬ v 68 ∨ ¬ v 378 ∨ v 444 ∨ ¬ v 6 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b35 : v 35 := u16x0 (d18385 v h) b3 (neg2 b17) (neg2 b85) (neg2 b508) b19 b34 (neg2 b20) (neg2 b102) b79 b289 b337 (neg2 b68) (neg2 b378) b444 b10
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b16 : ¬ v 16 := u12x2 (d18340 v h) (neg2 b17) b612 (neg2 b12) b8 b60 b3 b34 (neg2 b20) (neg2 b102) (neg2 b68) (neg2 b378)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b4 : v 4 := u8x3 (d18329 v h) b16 b612 (neg2 b85) b8 b34 (neg2 b102) (neg2 b58)
  have b26 : v 26 := u10x6 (d14173 v h) b78 b152 b157 b154 b159 b34 (neg2 b27) (neg2 b35) (neg2 b62)
  exact u4x4 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d18387 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 85 ∨ v 60 ∨ v 612 ∨ v 81 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 58 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ v 444 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b329 : v 329 := u9x0 (d18380 v h) (neg2 b17) b8 (neg2 b3) b60 b81 (neg2 b20) (neg2 b58) (neg2 b378)
  have b16 : v 16 := u8x0 (d18329 v h) b612 (neg2 b85) b4 b8 b34 (neg2 b102) (neg2 b58)
  have b614 : ¬ v 614 := u3x0 h.g39.c3454 (neg2 b329) b34
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b275 : ¬ v 275 := u5x0 (d10274 v h) b33 b614 b612 (neg2 b102)
  have b445 : ¬ v 445 := u3x0 h.g26.c2315 (neg2 b317) b24
  have b389 : ¬ v 389 := u2x0 h.g23.c2087 b275
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  exact u2x2 h.g23.c2091 (neg2 b390) (neg2 b335)

theorem d18388 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 102 ∨ ¬ v 101 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b612 : ¬ v 612 := u3x0 (d13544 v h) (neg2 b508) (neg2 b476)
  have b60 : ¬ v 60 := u3x1 h.g29.c2554 (neg2 b508) b34
  have b21 : ¬ v 21 := u6x1 (d18360 v h) (neg2 b508) (neg2 b20) (neg2 b68) b444 (neg2 b18)
  have b85 : v 85 := u16x0 (d18383 v h) (neg2 b508) b19 (neg2 b27) (neg2 b20) (neg2 b102) (neg2 b101) (neg2 b68) b59 (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b17 : v 17 := u10x0 (d18384 v h) b21 (neg2 b63) b19 (neg2 b20) (neg2 b58) b373 (neg2 b378) b444 (neg2 b18)
  have b3 : ¬ v 3 := u14x0 (d18387 v h) (neg2 b17) (neg2 b85) b60 b612 b81 (neg2 b20) (neg2 b102) (neg2 b58) b59 (neg2 b378) b5 b444 (neg2 b18)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  exact u19x19 (d18386 v h) b3 b78 (neg2 b17) (neg2 b85) (neg2 b508) b19 (neg2 b27) b34 (neg2 b20) (neg2 b102) b154 b79 b289 b337 (neg2 b68) (neg2 b378) b444 (neg2 b6) b10

theorem d18389 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 93 ∨ ¬ v 39 ∨ v 291 ∨ v 339 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ v 243 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 507 ∨ v 575 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b288 : ¬ v 288 := u1x0 (d17286 v h) 
  have b336 : ¬ v 336 := u1x0 (d17296 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b576 : v 576 := u9x3 (d13753 v h) b575 b21 b508 b19 b443 b444 b507 (neg2 b93)
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b65 : v 65 := u2x1 h.g35.c3056 (neg2 b576)
  have b31 : v 31 := u3x2 h.g28.c2432 (neg2 b476) (neg2 b65)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b35 : ¬ v 35 := u4x2 h.g5.c437 (neg2 b27) (neg2 b31) (neg2 b39)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b86 : ¬ v 86 := u12x8 (d5708 v h) b35 b19 b444 b336 b288 (neg2 b102) b339 b291 b289 b337 b443
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  exact u2x2 h.g10.c923 (neg2 b177) b86

theorem d18390 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 154 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b74 : v 74 := u1x0 (d17281 v h) 
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b152 : ¬ v 152 := u2x0 h.g9.c813 b85
  have b142 : ¬ v 142 := u2x0 h.g9.c785 b85
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b138 : v 138 := u4x3 (d10378 v h) (neg2 b62) b137 b136
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b291 : ¬ v 291 := u4x0 (d12134 v h) (neg2 b138) (neg2 b18) (neg2 b173)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b21 : v 21 := u19x0 (d18389 v h) (neg2 b93) (neg2 b39) b291 b339 b508 b19 (neg2 b27) b243 b79 b289 b337 b507 b575 b443 b5 (neg2 b29) b444 (neg2 b9)
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b143 : v 143 := u6x3 (d9809 v h) (neg2 b58) (neg2 b57) b144 b2 b142
  have b153 : v 153 := u6x3 (d9817 v h) b78 (neg2 b74) b154 b152 b26
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b31 : v 31 := u2x1 h.g9.c818 (neg2 b153)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d18392 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 35 ∨ v 21 ∨ v 78 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 243 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 507 ∨ v 575 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b93 : v 93 := u2x1 h.g11.c968 (neg2 b193)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  exact u19x19 (d18389 v h) b21 (neg2 b93) (neg2 b39) b291 b339 b508 b19 (neg2 b27) b243 b79 b289 b337 b507 b575 b443 b5 (neg2 b29) b444 (neg2 b9)

theorem d18393 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 38 ∨ v 35 ∨ v 179 ∨ v 19 ∨ ¬ v 102 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 443 ∨ v 5 ∨ v 444 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b11 : ¬ v 11 := u4x1 h.g1.c107 (neg2 b9) (neg2 b37) (neg2 b38)
  have b177 : ¬ v 177 := u2x0 h.g10.c925 b11
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b93 : v 93 := u2x1 h.g10.c926 (neg2 b178)
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b193 : v 193 := u10x1 (d18257 v h) b35 b19 (neg2 b93) (neg2 b102) b79 b289 b337 b443 b444
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d18394 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 60 ∨ v 21 ∨ v 252 ∨ v 78 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 243 ∨ v 79 ∨ v 289 ∨ v 337 ∨ v 507 ∨ ¬ v 379 ∨ v 411 ∨ v 575 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : ¬ v 575 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b72 : v 72 := u1x0 (d17279 v h) 
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b38 : v 38 := u19x0 (d18392 v h) b35 b21 b78 b508 b19 (neg2 b27) b34 b243 b79 b289 b337 b507 b575 b443 b5 (neg2 b29) b444 (neg2 b9)
  have b37 : ¬ v 37 := u13x0 (d18393 v h) (neg2 b38) b35 b179 b19 (neg2 b102) b79 b289 b337 b443 b5 b444 (neg2 b9)
  have b612 : v 612 := u10x3 (d14012 v h) (neg2 b102) (neg2 b379) b508 b34 b37 b10 b411 b507 b60
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b81 : ¬ v 81 := u2x1 h.g39.c3436 (neg2 b612)
  have b32 : v 32 := u3x2 h.g28.c2433 (neg2 b476) (neg2 b66)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b27) (neg2 b32)
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d18395 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 21 ∨ ¬ v 85 ∨ v 78 ∨ v 3 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ v 34 ∨ v 154 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ v 443 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b35 : v 35 := u23x0 (d18394 v h) b60 b21 b252 b78 b508 b19 (neg2 b27) b34 b243 b79 b289 b337 b507 (neg2 b379) b411 b575 b443 b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b4 : v 4 := u9x4 (d15039 v h) b8 b10 (neg2 b379) b508 (neg2 b62) b507 (neg2 b85) b60
  have b12 : v 12 := u6x1 (d15775 v h) b544 (neg2 b85) b3 (neg2 b58) b60
  have b26 : ¬ v 26 := u4x2 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b27)
  have b38 : ¬ v 38 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  exact u10x10 (d14173 v h) b78 b152 b157 b154 b159 b34 b26 (neg2 b27) (neg2 b35) (neg2 b62)

theorem d18396 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 349 ∨ v 301 ∨ v 352 ∨ v 304 ∨ v 21 ∨ ¬ v 85 ∨ v 508 ∨ v 507 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b351 : ¬ v 351 := u3x0 h.g21.c1874 (neg2 b93) b21
  have b303 : ¬ v 303 := u3x0 h.g17.c1502 (neg2 b93) b21
  exact u11x11 (d14848 v h) b10 b304 b508 b352 b351 b303 b301 b349 (neg2 b62) b507 (neg2 b85)

theorem d18397 (v : Nat → Prop) (h : Inputs v) : v 548 ∨ v 7 ∨ ¬ v 86 ∨ v 17 ∨ v 19 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : ¬ v 548 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b547 : ¬ v 547 := u2x0 h.g31.c2745 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b445 : v 445 := u8x6 (d17448 v h) b17 b19 (neg2 b58) b443 (neg2 b86) b548 b444
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b550 : ¬ v 550 := u5x1 (d17429 v h) b17 (neg2 b445) b7 (neg2 b378)
  exact u6x6 (d10148 v h) b19 (neg2 b287) (neg2 b86) b548 b547 b550

theorem d18398 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 60 ∨ v 21 ∨ ¬ v 85 ∨ v 78 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b73 : v 73 := u1x0 (d17280 v h) 
  have b75 : v 75 := u1x0 (d17283 v h) 
  have b57 : v 57 := u1x0 (d17278 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b17 : ¬ v 17 := u4x0 h.g4.c339 (neg2 b20) (neg2 b33) (neg2 b36)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b377 : v 377 := u2x0 h.g26.c2276 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b95 : ¬ v 95 := u9x0 (d18333 v h) b35 b19 (neg2 b102) b79 b289 b337 b443 b444
  have b88 : ¬ v 88 := u10x0 (d18354 v h) b136 b35 b34 (neg2 b102) b289 b337 b443 b444 (neg2 b18)
  have b38 : v 38 := u19x0 (d18392 v h) b35 b21 b78 b508 b19 (neg2 b27) b34 b243 b79 b289 b337 b507 b575 b443 b5 (neg2 b29) b444 (neg2 b9)
  have b40 : v 40 := u8x7 (d5263 v h) (neg2 b60) b443 (neg2 b377) b444 (neg2 b102) b34 b35
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b37 : ¬ v 37 := u13x0 (d18393 v h) (neg2 b38) b35 b179 b19 (neg2 b102) b79 b289 b337 b443 b5 b444 (neg2 b9)
  have b24 : ¬ v 24 := u4x1 h.g4.c358 (neg2 b20) (neg2 b36) (neg2 b40)
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b81 : v 81 := u6x0 (d9888 v h) (neg2 b73) b259 b21 b257 b258
  have b301 : ¬ v 301 := u3x0 h.g17.c1490 (neg2 b81) b37
  have b349 : ¬ v 349 := u3x0 h.g21.c1862 (neg2 b81) b37
  have b93 : ¬ v 93 := u10x0 (d18396 v h) b349 b301 b352 b304 b21 (neg2 b85) b508 b507 b10
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b178 : ¬ v 178 := u2x0 h.g10.c926 b93
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b177 : v 177 := u6x3 (d9832 v h) b79 (neg2 b57) b179 b5 b178
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b11 : v 11 := u2x1 h.g10.c925 (neg2 b177)
  have b30 : ¬ v 30 := u4x3 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b29)
  have b7 : ¬ v 7 := u4x0 h.g1.c104 (neg2 b11) (neg2 b36) (neg2 b38)
  have b548 : v 548 := u8x0 (d18397 v h) b7 (neg2 b86) b17 b19 (neg2 b58) (neg2 b378) b444
  have b64 : ¬ v 64 := u3x1 h.g28.c2431 (neg2 b476) b30
  exact u2x2 h.g32.c2759 (neg2 b548) b64

theorem d18399 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 78 ∨ v 3 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 154 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b242 : ¬ v 242 := u1x0 (d17304 v h) 
  have b241 : ¬ v 241 := u1x0 (d17303 v h) 
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b62 : v 62 := u1x0 (d17275 v h) 
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b85 : v 85 := u16x0 (d18390 v h) b78 b508 b19 (neg2 b27) b34 b154 b243 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b10 : ¬ v 10 := u2x0 (d18213 v h) (neg2 b9)
  have b60 : v 60 := u19x0 (d18395 v h) b21 (neg2 b85) b78 b3 b508 b19 (neg2 b27) b34 b154 b243 b79 (neg2 b58) b443 b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  have b26 : v 26 := u3x2 h.g27.c2428 (neg2 b476) (neg2 b60)
  have b612 : ¬ v 612 := u3x0 h.g39.c3438 (neg2 b60) b34
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b26) (neg2 b27)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b35 : v 35 := u18x0 (d18398 v h) (neg2 b60) b21 (neg2 b85) b78 b508 b19 (neg2 b27) (neg2 b20) b243 b79 (neg2 b58) (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b509 : v 509 := u12x2 (d12964 v h) (neg2 b378) b507 b612 b508 b34 b8 (neg2 b62) b544 b4 (neg2 b85) (neg2 b102)
  have b299 : ¬ v 299 := u7x4 (d11693 v h) (neg2 b62) (neg2 b379) b10 b8 b4 (neg2 b85)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d18400 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 154 ∨ v 243 ∨ v 79 ∨ ¬ v 68 ∨ v 59 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b476 : v 476 := u1x0 (d17274 v h) 
  have b58 : v 58 := u2x1 h.g7.c614 (neg2 b68)
  have b376 : v 376 := u2x0 h.g24.c2150 (neg2 b58)
  have b78 : ¬ v 78 := u3x1 h.g7.c616 (neg2 b68) b3
  have b21 : v 21 := u18x0 (d18399 v h) b78 b3 b508 b19 (neg2 b27) (neg2 b20) b154 b243 b79 (neg2 b58) (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b6) (neg2 b9)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b323 : v 323 := u6x0 (d16256 v h) (neg2 b20) (neg2 b21) (neg2 b68) (neg2 b376) (neg2 b18)
  have b60 : ¬ v 60 := u3x1 h.g27.c2428 (neg2 b476) b26
  have b413 : v 413 := u4x1 (d10605 v h) b3 b60 (neg2 b323)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b275 : ¬ v 275 := u3x1 h.g24.c2183 (neg2 b413) b3
  have b385 : ¬ v 385 := u2x0 h.g23.c2077 (neg2 b281)
  have b393 : ¬ v 393 := u2x0 h.g23.c2098 b275
  exact u9x9 (d17612 v h) (neg2 b9) (neg2 b18) b393 b385 (neg2 b21) b59 (neg2 b376) (neg2 b378) (neg2 b20)

theorem d18401 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 85 ∨ v 78 ∨ ¬ v 3 ∨ v 508 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 243 ∨ v 79 ∨ ¬ v 58 ∨ ¬ v 378 ∨ v 5 ∨ ¬ v 29 ∨ v 444 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : v 36 := u1x0 (d17653 v h) 
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b289 : ¬ v 289 := u3x0 h.g16.c1396 (neg2 b58) b5
  have b337 : ¬ v 337 := u3x0 h.g20.c1768 (neg2 b58) b5
  have b507 : ¬ v 507 := u2x0 h.g29.c2537 (neg2 b58)
  have b379 : v 379 := u2x0 h.g29.c2528 (neg2 b58)
  have b411 : ¬ v 411 := u2x0 h.g24.c2159 (neg2 b58)
  have b575 : ¬ v 575 := u2x0 h.g34.c3042 (neg2 b58)
  have b443 : ¬ v 443 := u2x0 (d17453 v h) (neg2 b378)
  have b33 : v 33 := u7x0 (d17801 v h) b5 b508 b444 b21 (neg2 b58) b443
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b60 : v 60 := u23x1 (d18394 v h) b35 b21 b252 b78 b508 b19 (neg2 b27) b34 b243 b79 b289 b337 b507 (neg2 b379) b411 b575 b443 b5 (neg2 b29) b444 (neg2 b6) (neg2 b9)
  exact u18x18 (d18398 v h) b35 (neg2 b60) b21 (neg2 b85) b78 b508 b19 (neg2 b27) (neg2 b20) b243 b79 (neg2 b58) (neg2 b378) b5 (neg2 b29) b444 (neg2 b18) (neg2 b9)

end Cached8101.AsymSevenEight
