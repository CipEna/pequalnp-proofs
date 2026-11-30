import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup15

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10212 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 287 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u3x3 h.g35.c3109 (neg2 b581) (neg2 b287) b27

theorem d10213 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 26 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u3x3 h.g35.c3108 (neg2 b581) (neg2 b281) b26

theorem d10214 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 29 ∨ v 582 ∨ v 579 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b579 : ¬ v 579 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b581 : v 581 := u5x3 h.g35.c3081 (neg2 b94) b579 b580 b582
  exact u3x3 h.g35.c3111 (neg2 b581) (neg2 b299) b29

theorem d10215 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u2x2 h.g36.c3147 (neg2 b585) b311

theorem d10216 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 305 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u3x3 h.g36.c3153 (neg2 b585) (neg2 b305) b38

theorem d10217 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 287 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u3x3 h.g36.c3150 (neg2 b585) (neg2 b287) b35

theorem d10218 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 33 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u3x3 h.g36.c3148 (neg2 b585) (neg2 b275) b33

theorem d10219 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 299 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u3x3 h.g36.c3152 (neg2 b585) (neg2 b299) b37

theorem d10220 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 293 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u3x3 h.g36.c3151 (neg2 b585) (neg2 b293) b36

theorem d10221 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 34 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u3x3 h.g36.c3149 (neg2 b585) (neg2 b281) b34

theorem d10222 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 317 ∨ v 586 ∨ ¬ v 95 ∨ v 584 ∨ v 583 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b585 : v 585 := u5x3 h.g35.c3122 (neg2 b95) b583 b584 b586
  exact u3x3 h.g36.c3154 (neg2 b585) (neg2 b317) b40

theorem d10223 (v : Nat → Prop) (h : Inputs v) : v 359 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : ¬ v 359 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u2x2 h.g36.c3197 (neg2 b590) b359

theorem d10224 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 329 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u3x3 h.g36.c3199 (neg2 b590) (neg2 b329) b42

theorem d10225 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 347 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u3x3 h.g36.c3202 (neg2 b590) (neg2 b347) b45

theorem d10226 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 341 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u3x3 h.g36.c3201 (neg2 b590) (neg2 b341) b44

theorem d10227 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 335 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u3x3 h.g36.c3200 (neg2 b590) (neg2 b335) b43

theorem d10228 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 353 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u3x3 h.g36.c3203 (neg2 b590) (neg2 b353) b46

theorem d10229 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 365 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u3x3 h.g36.c3204 (neg2 b590) (neg2 b365) b48

theorem d10230 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 323 ∨ ¬ v 96 ∨ v 587 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b590 : v 590 := u4x3 (d4244 v h) (neg2 b96) b588 b587
  exact u3x3 h.g36.c3198 (neg2 b590) (neg2 b323) b41

theorem d10231 (v : Nat → Prop) (h : Inputs v) : v 311 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b311 : ¬ v 311 := fun z => rejected (Or.inl z)
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u2x2 h.g37.c3230 (neg2 b593) b311

theorem d10232 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 293 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u3x3 h.g37.c3234 (neg2 b593) (neg2 b293) b52

theorem d10233 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 305 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u3x3 h.g37.c3236 (neg2 b593) (neg2 b305) b54

theorem d10234 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 50 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u3x3 h.g37.c3232 (neg2 b593) (neg2 b281) b50

theorem d10235 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 275 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u3x3 h.g37.c3231 (neg2 b593) (neg2 b275) b49

theorem d10236 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 287 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u3x3 h.g37.c3233 (neg2 b593) (neg2 b287) b51

theorem d10237 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 53 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u3x3 h.g37.c3235 (neg2 b593) (neg2 b299) b53

theorem d10238 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 317 ∨ ¬ v 97 ∨ v 592 ∨ v 591 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b591 : ¬ v 591 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b593 : v 593 := u4x1 (d4245 v h) (neg2 b97) b591 b592
  exact u3x3 h.g37.c3237 (neg2 b593) (neg2 b317) b56

theorem d10239 (v : Nat → Prop) (h : Inputs v) : v 317 ∨ ¬ v 98 ∨ v 595 ∨ v 596 ∨ v 598 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : ¬ v 317 := fun z => rejected (Or.inl z)
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b597 : v 597 := u5x3 h.g37.c3255 (neg2 b98) b595 b596 b598
  exact u2x2 h.g37.c3280 (neg2 b597) b317

theorem d10240 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 305 ∨ ¬ v 98 ∨ v 595 ∨ v 596 ∨ v 598 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b597 : v 597 := u5x3 h.g37.c3255 (neg2 b98) b595 b596 b598
  exact u3x3 h.g37.c3286 (neg2 b597) (neg2 b305) b11

theorem d10242 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 293 ∨ ¬ v 98 ∨ v 595 ∨ v 596 ∨ v 598 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b597 : v 597 := u5x3 h.g37.c3255 (neg2 b98) b595 b596 b598
  exact u3x3 h.g37.c3284 (neg2 b597) (neg2 b293) b7

theorem d10244 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 287 ∨ ¬ v 98 ∨ v 595 ∨ v 596 ∨ v 598 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b597 : v 597 := u5x3 h.g37.c3255 (neg2 b98) b595 b596 b598
  exact u3x3 h.g37.c3283 (neg2 b597) (neg2 b287) b5

theorem d10245 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 1 ∨ ¬ v 98 ∨ v 595 ∨ v 596 ∨ v 598 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b595 : ¬ v 595 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b597 : v 597 := u5x3 h.g37.c3255 (neg2 b98) b595 b596 b598
  exact u3x3 h.g37.c3281 (neg2 b597) (neg2 b275) b1

theorem d10247 (v : Nat → Prop) (h : Inputs v) : v 317 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : ¬ v 317 := fun z => rejected (Or.inl z)
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inl z))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u2x2 h.g37.c3321 (neg2 b601) b317

theorem d10248 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ ¬ v 305 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u3x3 h.g37.c3327 (neg2 b601) (neg2 b305) b12

theorem d10249 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 293 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u3x3 h.g37.c3325 (neg2 b601) (neg2 b293) b8

theorem d10250 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 311 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u3x3 h.g37.c3328 (neg2 b601) (neg2 b311) b14

theorem d10251 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 4 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u3x3 h.g37.c3323 (neg2 b601) (neg2 b281) b4

theorem d10252 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 287 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u3x3 h.g37.c3324 (neg2 b601) (neg2 b287) b6

theorem d10253 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 275 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u3x3 h.g37.c3322 (neg2 b601) (neg2 b275) b3

theorem d10254 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 299 ∨ v 602 ∨ v 600 ∨ ¬ v 99 ∨ v 599 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b601 : v 601 := u5x3 h.g37.c3296 (neg2 b99) b599 b600 b602
  exact u3x3 h.g37.c3326 (neg2 b601) (neg2 b299) b10

theorem d10255 (v : Nat → Prop) (h : Inputs v) : v 317 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : ¬ v 317 := fun z => rejected (Or.inl z)
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u2x2 h.g38.c3362 (neg2 b605) b317

theorem d10256 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 311 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3369 (neg2 b605) (neg2 b311) b23

theorem d10257 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3363 (neg2 b605) (neg2 b275) b17

theorem d10258 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 20 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3366 (neg2 b605) (neg2 b293) b20

theorem d10259 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 305 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3368 (neg2 b605) (neg2 b305) b22

theorem d10260 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 18 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3364 (neg2 b605) (neg2 b281) b18

theorem d10261 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 287 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3365 (neg2 b605) (neg2 b287) b19

theorem d10262 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 299 ∨ ¬ v 100 ∨ v 604 ∨ v 603 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b603 : ¬ v 603 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b605 : v 605 := u5x3 h.g37.c3337 (neg2 b100) b603 b604 b606
  exact u3x3 h.g38.c3367 (neg2 b605) (neg2 b299) b21

theorem d10263 (v : Nat → Prop) (h : Inputs v) : v 317 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : ¬ v 317 := fun z => rejected (Or.inl z)
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inl z))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u2x2 h.g38.c3403 (neg2 b609) b317

theorem d10264 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 293 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u3x3 h.g38.c3407 (neg2 b609) (neg2 b293) b28

theorem d10265 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u3x3 h.g38.c3404 (neg2 b609) (neg2 b275) b25

theorem d10266 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 311 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u3x3 h.g38.c3410 (neg2 b609) (neg2 b311) b31

theorem d10267 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 305 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u3x3 h.g38.c3409 (neg2 b609) (neg2 b305) b30

theorem d10268 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 287 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u3x3 h.g38.c3406 (neg2 b609) (neg2 b287) b27

theorem d10269 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 26 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u3x3 h.g38.c3405 (neg2 b609) (neg2 b281) b26

theorem d10270 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 29 ∨ v 610 ∨ v 608 ∨ ¬ v 101 ∨ v 607 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b609 : v 609 := u5x3 h.g38.c3378 (neg2 b101) b607 b608 b610
  exact u3x3 h.g38.c3408 (neg2 b609) (neg2 b299) b29

theorem d10271 (v : Nat → Prop) (h : Inputs v) : v 317 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : ¬ v 317 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u2x2 h.g39.c3444 (neg2 b613) b317

theorem d10272 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 305 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u3x3 h.g39.c3450 (neg2 b613) (neg2 b305) b38

theorem d10273 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 287 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u3x3 h.g39.c3447 (neg2 b613) (neg2 b287) b35

theorem d10274 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 33 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u3x3 h.g39.c3445 (neg2 b613) (neg2 b275) b33

theorem d10275 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 299 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u3x3 h.g39.c3449 (neg2 b613) (neg2 b299) b37

theorem d10276 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 293 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u3x3 h.g39.c3448 (neg2 b613) (neg2 b293) b36

theorem d10277 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 311 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u3x3 h.g39.c3451 (neg2 b613) (neg2 b311) b39

theorem d10278 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 34 ∨ v 614 ∨ v 612 ∨ ¬ v 102 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b611 : ¬ v 611 := u1x0 (d8775 v h) 
  have b613 : v 613 := u5x3 h.g38.c3419 (neg2 b102) b611 b612 b614
  exact u3x3 h.g39.c3446 (neg2 b613) (neg2 b281) b34

theorem d10279 (v : Nat → Prop) (h : Inputs v) : v 365 ∨ ¬ v 103 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : ¬ v 365 := fun z => rejected (Or.inl z)
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  exact u2x2 h.g39.c3494 (neg2 b618) b365

theorem d10281 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 341 ∨ ¬ v 103 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  exact u3x3 h.g39.c3498 (neg2 b618) (neg2 b341) b44

theorem d10282 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 353 ∨ ¬ v 103 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  exact u3x3 h.g39.c3500 (neg2 b618) (neg2 b353) b46

theorem d10283 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 323 ∨ ¬ v 103 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  exact u3x3 h.g39.c3495 (neg2 b618) (neg2 b323) b41

theorem d10284 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 335 ∨ ¬ v 103 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  exact u3x3 h.g39.c3497 (neg2 b618) (neg2 b335) b43

theorem d10285 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 329 ∨ ¬ v 103 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  exact u3x3 h.g39.c3496 (neg2 b618) (neg2 b329) b42

theorem d10286 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 347 ∨ ¬ v 103 ∨ v 615 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b618 : v 618 := u4x1 (d4246 v h) (neg2 b103) b615 b616
  exact u3x3 h.g39.c3499 (neg2 b618) (neg2 b347) b45

theorem d10287 (v : Nat → Prop) (h : Inputs v) : v 317 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : ¬ v 317 := fun z => rejected (Or.inl z)
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u2x2 h.g40.c3527 (neg2 b621) b317

theorem d10288 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 293 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u3x3 h.g40.c3531 (neg2 b621) (neg2 b293) b52

theorem d10289 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 305 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u3x3 h.g40.c3533 (neg2 b621) (neg2 b305) b54

theorem d10290 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 311 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b311 : v 311 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u3x3 h.g40.c3534 (neg2 b621) (neg2 b311) b55

theorem d10291 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 50 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u3x3 h.g40.c3529 (neg2 b621) (neg2 b281) b50

theorem d10292 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 275 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u3x3 h.g40.c3528 (neg2 b621) (neg2 b275) b49

theorem d10293 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 53 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u3x3 h.g40.c3532 (neg2 b621) (neg2 b299) b53

theorem d10294 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 287 ∨ ¬ v 104 ∨ v 620 ∨ v 619 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b621 : v 621 := u4x1 (d4247 v h) (neg2 b104) b619 b620
  exact u3x3 h.g40.c3530 (neg2 b621) (neg2 b287) b51

theorem d10295 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u2x2 h.g23.c2036 (neg2 b372) (neg2 b80)

theorem d10296 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u2x2 h.g23.c2038 (neg2 b372) (neg2 b82)

theorem d10298 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u2x2 h.g23.c2034 (neg2 b372) (neg2 b78)

theorem d10299 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u2x2 h.g23.c2035 (neg2 b372) (neg2 b79)

theorem d10300 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u2x2 h.g23.c2037 (neg2 b372) (neg2 b81)

theorem d10301 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u2x2 h.g23.c2039 (neg2 b372) (neg2 b83)

theorem d10302 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 381 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u3x3 h.g23.c2045 (neg2 b372) (neg2 b381) b13

theorem d10303 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 380 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u3x3 h.g23.c2044 (neg2 b372) (neg2 b380) b11

theorem d10304 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 377 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u3x3 h.g23.c2041 (neg2 b372) (neg2 b377) b5

theorem d10305 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 378 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u3x3 h.g23.c2042 (neg2 b372) (neg2 b378) b7

theorem d10306 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 379 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u3x3 h.g23.c2043 (neg2 b372) (neg2 b379) b9

theorem d10307 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 2 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u3x3 h.g23.c2040 (neg2 b372) (neg2 b376) b2

theorem d10308 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 382 ∨ v 374 ∨ v 375 ∨ v 373 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b372 : v 372 := u4x0 h.g23.c2031 b373 b374 b375
  exact u3x3 h.g23.c2046 (neg2 b372) (neg2 b382) b15

theorem d10309 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u2x2 h.g12.c1050 (neg2 b209) b101

theorem d10310 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u2x2 h.g42.c3935 (neg2 b209) (neg2 b241)

theorem d10311 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u2x2 h.g42.c3936 (neg2 b209) (neg2 b242)

theorem d10312 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u2x2 h.g42.c3937 (neg2 b209) (neg2 b243)

theorem d10313 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u2x2 (d9111 v h) (neg2 b209) b36

theorem d10314 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 103 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 h.g12.c1055 (neg2 b209) (neg2 b103) b44

theorem d10315 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 104 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 h.g12.c1056 (neg2 b209) (neg2 b104) b52

theorem d10316 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 477 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 (d9425 v h) (neg2 b209) (neg2 b477) (neg2 b507)

theorem d10317 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 477 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 (d9426 v h) (neg2 b209) (neg2 b477) (neg2 b508)

theorem d10318 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 478 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 (d9427 v h) (neg2 b478) (neg2 b209) (neg2 b507)

theorem d10319 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 509 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 (d9428 v h) (neg2 b209) (neg2 b478) (neg2 b509)

theorem d10320 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 8 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 h.g12.c1052 (neg2 b209) (neg2 b99) b8

theorem d10321 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 478 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b478 : v 478 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 (d9429 v h) (neg2 b478) (neg2 b209) (neg2 b508)

theorem d10322 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 20 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 h.g12.c1053 (neg2 b209) (neg2 b100) b20

theorem d10323 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 7 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 h.g12.c1051 (neg2 b209) (neg2 b98) b7

theorem d10324 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 507 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b205 : ¬ v 205 := u1x0 (d9074 v h) 
  have b209 : v 209 := u5x4 h.g11.c1012 b205 b206 b207 b208
  exact u3x3 (d9453 v h) (neg2 b476) (neg2 b209) (neg2 b507)

theorem d10325 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 h.g41.c3717 (neg2 b137) (neg2 b170)

theorem d10326 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 h.g40.c3597 (neg2 b69) (neg2 b170)

theorem d10327 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 h.g10.c875 (neg2 b170) b73

theorem d10328 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 h.g40.c3590 (neg2 b68) (neg2 b170)

theorem d10329 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 h.g40.c3605 (neg2 b70) (neg2 b170)

theorem d10330 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 h.g40.c3710 (neg2 b136) (neg2 b170)

theorem d10331 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 h.g41.c3725 (neg2 b138) (neg2 b170)

theorem d10332 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 (d5400 v h) (neg2 b170) b6

theorem d10333 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 (d9056 v h) (neg2 b170) b5

theorem d10334 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 172 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr z))
  have b170 : v 170 := u3x2 (d8409 v h) b172 b173
  exact u2x2 (d9078 v h) (neg2 b170) (neg2 b75)

theorem d10335 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 173 ∨ ¬ v 414 ∨ ¬ v 445 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b170 : ¬ v 170 := u3x0 (d9430 v h) (neg2 b445) (neg2 b414)
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d10338 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 173 ∨ ¬ v 445 ∨ ¬ v 375 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b170 : ¬ v 170 := u4x1 h.g40.c3589 (neg2 b67) (neg2 b375) (neg2 b445)
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d10339 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 173 ∨ ¬ v 67 ∨ ¬ v 444 ∨ ¬ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b170 : ¬ v 170 := u4x1 h.g40.c3587 (neg2 b67) (neg2 b374) (neg2 b444)
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d10340 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ v 173 ∨ ¬ v 444 ∨ ¬ v 67 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : ¬ v 172 := fun z => rejected (Or.inl z)
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b170 : ¬ v 170 := u4x1 h.g40.c3588 (neg2 b67) (neg2 b375) (neg2 b444)
  exact u3x3 (d8409 v h) b172 b173 b170

theorem d10342 (v : Nat → Prop) (h : Inputs v) : v 335 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : ¬ v 335 := fun z => rejected (Or.inl z)
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u2x2 h.g26.c2316 (neg2 b446) b335

theorem d10343 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2317 (neg2 b446) (neg2 b323) b17

theorem d10344 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 18 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2318 (neg2 b446) (neg2 b329) b18

theorem d10345 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 347 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2320 (neg2 b446) (neg2 b347) b21

theorem d10346 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 20 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2319 (neg2 b446) (neg2 b341) b20

theorem d10347 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 353 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2321 (neg2 b446) (neg2 b353) b22

theorem d10348 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 359 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2322 (neg2 b446) (neg2 b359) b23

theorem d10349 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 365 ∨ v 445 ∨ v 443 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b446 : v 446 := u4x3 h.g26.c2283 b443 b444 b445
  exact u3x3 h.g26.c2323 (neg2 b446) (neg2 b365) b24

theorem d10351 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 443 ∨ v 444 ∨ ¬ v 477 ∨ ¬ v 208 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b446 : ¬ v 446 := u4x2 h.g41.c3853 (neg2 b173) (neg2 b208) (neg2 b477)
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d10352 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 443 ∨ v 444 ∨ ¬ v 207 ∨ ¬ v 477 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b477 : v 477 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b446 : ¬ v 446 := u4x2 h.g41.c3844 (neg2 b172) (neg2 b207) (neg2 b477)
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d10353 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 443 ∨ v 444 ∨ ¬ v 243 ∨ ¬ v 509 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b446 : ¬ v 446 := u4x2 h.g41.c3893 (neg2 b173) (neg2 b243) (neg2 b509)
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d10356 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 443 ∨ v 444 ∨ ¬ v 476 ∨ ¬ v 207 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b446 : ¬ v 446 := u4x2 h.g41.c3843 (neg2 b172) (neg2 b207) (neg2 b476)
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d10357 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 443 ∨ v 444 ∨ ¬ v 507 ∨ ¬ v 243 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b446 : ¬ v 446 := u4x2 h.g41.c3890 (neg2 b173) (neg2 b243) (neg2 b507)
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d10358 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 443 ∨ v 444 ∨ ¬ v 243 ∨ ¬ v 508 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b446 : ¬ v 446 := u4x2 h.g41.c3892 (neg2 b173) (neg2 b243) (neg2 b508)
  exact u4x4 h.g26.c2283 b443 b444 b445 b446

theorem d10359 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : ¬ v 341 := fun z => rejected (Or.inl z)
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u2x2 h.g28.c2442 (neg2 b478) b341

theorem d10360 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 323 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u3x3 h.g28.c2443 (neg2 b478) (neg2 b323) b25

theorem d10361 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 329 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u3x3 h.g28.c2444 (neg2 b478) (neg2 b329) b26

theorem d10362 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 29 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u3x3 h.g28.c2446 (neg2 b478) (neg2 b347) b29

theorem d10363 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 365 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u3x3 h.g28.c2449 (neg2 b478) (neg2 b365) b32

theorem d10364 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 31 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u3x3 h.g28.c2448 (neg2 b478) (neg2 b359) b31

theorem d10365 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 353 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u3x3 h.g28.c2447 (neg2 b478) (neg2 b353) b30

theorem d10366 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 27 ∨ v 477 ∨ v 476 ∨ v 475 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b478 : v 478 := u4x3 h.g27.c2409 b475 b476 b477
  exact u3x3 h.g28.c2445 (neg2 b478) (neg2 b335) b27

theorem d10368 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 476 ∨ v 475 ∨ ¬ v 243 ∨ ¬ v 509 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b478 : ¬ v 478 := u4x2 h.g42.c3933 (neg2 b208) (neg2 b243) (neg2 b509)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d10371 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 476 ∨ v 475 ∨ ¬ v 243 ∨ ¬ v 508 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b478 : ¬ v 478 := u4x2 h.g42.c3932 (neg2 b208) (neg2 b243) (neg2 b508)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d10372 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 476 ∨ v 475 ∨ ¬ v 243 ∨ ¬ v 208 ∨ ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b478 : ¬ v 478 := u4x2 h.g42.c3930 (neg2 b208) (neg2 b243) (neg2 b507)
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d10374 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 476 ∨ v 475 ∨ ¬ v 507 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b478 : ¬ v 478 := u5x1 (d10318 v h) (neg2 b507) b208 b207 b206
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d10375 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 476 ∨ v 475 ∨ ¬ v 509 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b478 : ¬ v 478 := u5x0 (d10319 v h) (neg2 b509) b208 b207 b206
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d10376 (v : Nat → Prop) (h : Inputs v) : v 477 ∨ v 476 ∨ v 475 ∨ ¬ v 508 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b477 : ¬ v 477 := fun z => rejected (Or.inl z)
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b478 : ¬ v 478 := u5x1 (d10321 v h) (neg2 b508) b208 b207 b206
  exact u4x4 h.g27.c2409 b475 b476 b477 b478

theorem d10377 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g40.c3557 (neg2 b69) (neg2 b135)

theorem d10378 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g8.c741 (neg2 b135) (neg2 b62)

theorem d10380 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g8.c737 (neg2 b135) b72

theorem d10381 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g8.c738 (neg2 b135) (neg2 b59)

theorem d10382 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g8.c739 (neg2 b135) (neg2 b60)

theorem d10383 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g8.c740 (neg2 b135) (neg2 b61)

theorem d10384 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g8.c742 (neg2 b135) (neg2 b63)

theorem d10385 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g8.c744 (neg2 b135) (neg2 b65)

theorem d10387 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g40.c3550 (neg2 b68) (neg2 b135)

theorem d10388 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 h.g40.c3565 (neg2 b70) (neg2 b135)

theorem d10389 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u2x2 (d9084 v h) (neg2 b135) b2

theorem d10390 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 18 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u3x3 h.g8.c747 (neg2 b135) (neg2 b73) b18

theorem d10391 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 26 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u3x3 h.g8.c748 (neg2 b135) (neg2 b74) b26

theorem d10392 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 76 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u3x3 h.g8.c750 (neg2 b135) (neg2 b76) b42

theorem d10393 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 75 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u3x3 h.g8.c749 (neg2 b135) (neg2 b75) b34

theorem d10394 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 77 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u3x3 h.g8.c751 (neg2 b135) (neg2 b77) b50

theorem d10395 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 375 ∨ v 137 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b139 : ¬ v 139 := u1x0 (d9051 v h) 
  have b135 : v 135 := u5x0 h.g8.c736 b136 b137 b138 b139
  exact u3x3 (d9440 v h) (neg2 b135) (neg2 b375) (neg2 b413)

theorem d10396 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u2x2 h.g7.c603 (neg2 b67) (neg2 b62)

theorem d10397 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u2x2 h.g7.c605 (neg2 b67) (neg2 b64)

theorem d10398 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u2x2 h.g7.c601 (neg2 b67) (neg2 b60)

theorem d10399 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u2x2 h.g7.c606 (neg2 b67) (neg2 b65)

theorem d10400 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u2x2 h.g7.c600 (neg2 b67) (neg2 b59)

theorem d10402 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u2x2 h.g7.c602 (neg2 b67) (neg2 b61)

theorem d10404 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u2x2 h.g7.c607 (neg2 b67) (neg2 b66)

theorem d10405 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 25 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u3x3 h.g7.c610 (neg2 b67) (neg2 b74) b25

theorem d10406 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 17 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u3x3 h.g7.c609 (neg2 b67) (neg2 b73) b17

theorem d10407 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 75 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u3x3 h.g7.c611 (neg2 b67) (neg2 b75) b33

theorem d10408 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 77 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u3x3 h.g7.c613 (neg2 b67) (neg2 b77) b49

theorem d10409 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 72 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u3x3 h.g7.c608 (neg2 b67) (neg2 b72) b3

theorem d10410 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ v 68 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : v 67 := u5x0 h.g7.c598 b68 b69 b70 b71
  exact u3x3 h.g7.c612 (neg2 b67) (neg2 b76) b41

theorem d10413 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 70 ∨ v 172 ∨ v 173 ∨ ¬ v 445 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : ¬ v 67 := u5x4 (d10338 v h) b172 b173 (neg2 b445) (neg2 b375)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d10414 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 70 ∨ v 172 ∨ v 173 ∨ ¬ v 444 ∨ ¬ v 374 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : ¬ v 67 := u5x2 (d10339 v h) b172 b173 (neg2 b444) (neg2 b374)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d10415 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 70 ∨ v 172 ∨ v 173 ∨ ¬ v 444 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : ¬ v 71 := u1x0 (d9076 v h) 
  have b67 : ¬ v 67 := u5x3 (d10340 v h) b172 b173 (neg2 b444) (neg2 b375)
  exact u5x5 h.g7.c598 b67 b68 b69 b70 b71

theorem d10417 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u2x2 h.g24.c2173 (neg2 b412) b60

theorem d10419 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 12 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 h.g24.c2179 (neg2 b412) (neg2 b64) b12

theorem d10420 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ v 14 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 h.g24.c2180 (neg2 b412) (neg2 b65) b14

theorem d10421 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 16 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 h.g24.c2181 (neg2 b412) (neg2 b66) b16

theorem d10422 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 8 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 h.g24.c2177 (neg2 b412) (neg2 b62) b8

theorem d10423 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 375 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 (d9446 v h) (neg2 b70) (neg2 b412) (neg2 b375)

theorem d10424 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 3 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 h.g24.c2175 (neg2 b412) (neg2 b59) b3

theorem d10425 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 70 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 (d9452 v h) (neg2 b70) (neg2 b374) (neg2 b412)

theorem d10426 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 10 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 h.g24.c2178 (neg2 b412) (neg2 b63) b10

theorem d10427 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 6 ∨ v 414 ∨ v 413 ∨ v 411 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b412 : v 412 := u4x1 h.g24.c2157 b411 b413 b414
  exact u3x3 h.g24.c2176 (neg2 b412) (neg2 b61) b6

theorem d10429 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 411 ∨ ¬ v 136 ∨ ¬ v 374 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b412 : ¬ v 412 := u4x3 h.g40.c3554 (neg2 b68) (neg2 b136) (neg2 b374)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d10430 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 411 ∨ ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b412 : ¬ v 412 := u4x3 h.g40.c3555 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d10431 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 411 ∨ ¬ v 375 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b412 : ¬ v 412 := u4x3 h.g40.c3563 (neg2 b69) (neg2 b137) (neg2 b375)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d10432 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 411 ∨ ¬ v 374 ∨ ¬ v 69 ∨ ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b412 : ¬ v 412 := u4x3 h.g40.c3562 (neg2 b69) (neg2 b137) (neg2 b374)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d10434 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 411 ∨ ¬ v 443 ∨ ¬ v 137 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b412 : ¬ v 412 := u4x2 h.g41.c3719 (neg2 b137) (neg2 b172) (neg2 b443)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d10436 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 411 ∨ ¬ v 475 ∨ ¬ v 138 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b412 : ¬ v 412 := u4x2 h.g41.c3768 (neg2 b138) (neg2 b208) (neg2 b475)
  exact u4x4 h.g24.c2157 b411 b412 b413 b414

theorem d10440 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 323 ∨ v 445 ∨ v 444 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b443 : v 443 := u5x3 (d10343 v h) b17 (neg2 b323) b445 b444
  exact u2x2 (d8425 v h) b17 (neg2 b443)

theorem d10441 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr z))
  have b208 : v 208 := u4x1 (d10310 v h) (neg2 b241) b207 b206
  exact u2x2 h.g42.c3926 (neg2 b208) (neg2 b241)

theorem d10442 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b242 : v 242 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr z))
  have b208 : v 208 := u4x1 (d10311 v h) (neg2 b242) b207 b206
  exact u2x2 h.g42.c3927 (neg2 b208) (neg2 b242)

theorem d10443 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 137 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr z))
  have b136 : v 136 := u4x2 (d10377 v h) (neg2 b69) b137 b138
  exact u2x2 h.g40.c3558 (neg2 b69) (neg2 b136)

theorem d10445 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b241 : v 241 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr z)
  have b207 : v 207 := u3x1 (d10441 v h) (neg2 b241) b206
  exact u2x2 h.g42.c3918 (neg2 b207) (neg2 b241)

theorem d10446 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 323 ∨ v 477 ∨ v 476 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b477 : ¬ v 477 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b475 : v 475 := u5x4 (d10360 v h) b25 (neg2 b323) b477 b476
  exact u2x2 (d8420 v h) b25 (neg2 b475)

theorem d10447 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr z)
  have b172 : v 172 := u3x1 (d10329 v h) (neg2 b70) b173
  exact u2x2 h.g40.c3607 (neg2 b70) (neg2 b172)

theorem d10448 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr z)
  have b172 : v 172 := u3x1 (d10331 v h) (neg2 b138) b173
  exact u2x2 h.g41.c3727 (neg2 b138) (neg2 b172)

theorem d10449 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 138 ∨ ¬ v 445 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u4x1 h.g41.c3733 (neg2 b138) (neg2 b414) (neg2 b445)
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10450 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 413 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u4x1 h.g41.c3731 (neg2 b138) (neg2 b413) (neg2 b444)
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10451 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 443 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u4x1 h.g41.c3729 (neg2 b138) (neg2 b413) (neg2 b443)
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10452 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 443 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u4x1 h.g41.c3730 (neg2 b138) (neg2 b414) (neg2 b443)
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10453 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 414 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b414 : v 414 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u4x1 h.g41.c3732 (neg2 b138) (neg2 b414) (neg2 b444)
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10454 (v : Nat → Prop) (h : Inputs v) : v 411 ∨ ¬ v 443 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : ¬ v 411 := fun z => rejected (Or.inl z)
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : ¬ v 173 := u4x2 (d9471 v h) (neg2 b443) (neg2 b138) b411
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10455 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 137 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr z))
  have b136 : v 136 := u4x2 (d10381 v h) (neg2 b59) b137 b138
  exact u2x2 (d5409 v h) (neg2 b59) (neg2 b136)

theorem d10456 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 137 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr z))
  have b136 : v 136 := u4x2 (d10382 v h) (neg2 b60) b137 b138
  exact u2x2 h.g8.c753 (neg2 b136) (neg2 b60)

theorem d10457 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 136 ∨ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr z))
  have b137 : v 137 := u4x1 (d10388 v h) (neg2 b70) b136 b138
  exact u2x2 h.g40.c3567 (neg2 b70) (neg2 b137)

theorem d10458 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 69 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr z))
  have b68 : v 68 := u4x1 (d10400 v h) (neg2 b59) b69 b70
  exact u2x2 h.g7.c615 (neg2 b68) (neg2 b59)

theorem d10459 (v : Nat → Prop) (h : Inputs v) : v 381 ∨ ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : ¬ v 381 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b86 : ¬ v 86 := u5x2 (d9481 v h) b381 (neg2 b21) (neg2 b24) (neg2 b172)
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d10460 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 138 ∨ ¬ v 91 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : ¬ v 173 := u5x1 (d8324 v h) (neg2 b91) (neg2 b138) (neg2 b35) (neg2 b34)
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10461 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b173 : ¬ v 173 := u5x2 (d6957 v h) (neg2 b95) (neg2 b27) (neg2 b138) (neg2 b26)
  exact u2x2 (d10448 v h) (neg2 b138) b173

theorem d10462 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 29 ∨ v 243 ∨ v 242 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b241 : v 241 := u5x4 (d10001 v h) (neg2 b101) b29 b243 b242
  exact u2x2 (d9086 v h) (neg2 b241) b29

theorem d10463 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 33 ∨ v 509 ∨ v 508 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b507 : v 507 := u5x4 (d10122 v h) (neg2 b323) b33 b509 b508
  exact u2x2 (d8437 v h) (neg2 b507) b33

theorem d10464 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 323 ∨ ¬ v 89 ∨ v 560 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b560 : ¬ v 560 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b559 : v 559 := u5x3 (d10173 v h) b41 (neg2 b323) (neg2 b89) b560
  exact u2x2 (d8459 v h) (neg2 b559) b41

theorem d10465 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 275 ∨ ¬ v 90 ∨ v 564 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b564 : ¬ v 564 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b563 : v 563 := u5x4 (d10179 v h) b49 (neg2 b275) (neg2 b90) b564
  exact u2x2 (d8453 v h) (neg2 b563) b49

theorem d10466 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 323 ∨ ¬ v 96 ∨ v 588 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b587 : v 587 := u5x3 (d10230 v h) b41 (neg2 b323) (neg2 b96) b588
  exact u2x2 (d8460 v h) (neg2 b587) b41

theorem d10467 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 275 ∨ ¬ v 97 ∨ v 592 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b591 : v 591 := u5x4 (d10235 v h) b49 (neg2 b275) (neg2 b97) b592
  exact u2x2 (d8452 v h) (neg2 b591) b49

theorem d10468 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 323 ∨ ¬ v 103 ∨ v 616 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b103 : v 103 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b615 : v 615 := u5x3 (d10283 v h) b41 (neg2 b323) (neg2 b103) b616
  exact u2x2 (d8442 v h) (neg2 b615) b41

theorem d10469 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 275 ∨ ¬ v 104 ∨ v 620 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b620 : ¬ v 620 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b619 : v 619 := u5x4 (d10292 v h) b49 (neg2 b275) (neg2 b104) b620
  exact u2x2 (d8447 v h) (neg2 b619) b49

theorem d10470 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 18 ∨ v 137 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b138 : v 138 := u5x4 (d10390 v h) (neg2 b73) b18 b137 b136
  exact u2x2 (d9644 v h) b18 (neg2 b138)

theorem d10471 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 17 ∨ v 68 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : v 70 := u5x4 (d10406 v h) (neg2 b73) b17 b68 b69
  exact u2x2 (d9094 v h) (neg2 b70) b17

theorem d10472 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 72 ∨ v 68 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : v 70 := u5x4 (d10409 v h) b3 (neg2 b72) b68 b69
  exact u2x2 (d9089 v h) (neg2 b70) b3

theorem d10473 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 375 ∨ v 414 ∨ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b411 : v 411 := u5x4 (d10423 v h) (neg2 b70) (neg2 b375) b414 b413
  exact u3x3 (d9443 v h) (neg2 b411) (neg2 b375) (neg2 b70)

theorem d10474 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 3 ∨ v 414 ∨ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b411 : v 411 := u5x4 (d10424 v h) (neg2 b59) b3 b414 b413
  exact u2x2 (d8448 v h) (neg2 b411) b3

theorem d10475 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 70 ∨ v 414 ∨ v 413 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b411 : v 411 := u5x4 (d10425 v h) (neg2 b374) (neg2 b70) b414 b413
  exact u3x3 (d9447 v h) (neg2 b70) (neg2 b411) (neg2 b374)

theorem d10476 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 275 ∨ v 546 ∨ v 544 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b543 : v 543 := u6x4 (d10142 v h) b3 (neg2 b275) b546 b544 (neg2 b85)
  exact u2x2 (d8449 v h) (neg2 b543) b3

theorem d10477 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ ¬ v 86 ∨ v 548 ∨ v 550 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b547 : v 547 := u6x4 (d10145 v h) (neg2 b275) b17 (neg2 b86) b548 b550
  exact u2x2 (d8422 v h) (neg2 b547) b17

theorem d10478 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ v 554 ∨ v 552 ∨ ¬ v 87 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b554 : ¬ v 554 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b552 : ¬ v 552 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b551 : v 551 := u6x4 (d10153 v h) b25 (neg2 b275) b554 b552 (neg2 b87)
  exact u2x2 (d8419 v h) (neg2 b551) b25

theorem d10479 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 33 ∨ v 558 ∨ v 556 ∨ ¬ v 88 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b558 : ¬ v 558 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b556 : ¬ v 556 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b555 : v 555 := u6x4 (d10161 v h) (neg2 b275) b33 b558 b556 (neg2 b88)
  exact u2x2 (d8440 v h) (neg2 b555) b33

theorem d10480 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 1 ∨ v 570 ∨ v 568 ∨ ¬ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b570 : ¬ v 570 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b567 : v 567 := u6x3 (d10189 v h) (neg2 b275) b1 b570 b568 (neg2 b91)
  exact u2x2 (d8415 v h) (neg2 b567) b1

theorem d10481 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 275 ∨ v 574 ∨ v 572 ∨ ¬ v 92 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b574 : ¬ v 574 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b571 : v 571 := u6x4 (d10198 v h) b3 (neg2 b275) b574 b572 (neg2 b92)
  exact u2x2 (d8450 v h) (neg2 b571) b3

theorem d10482 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ v 576 ∨ v 578 ∨ ¬ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b575 : v 575 := u6x4 (d10204 v h) (neg2 b275) b17 b576 b578 (neg2 b93)
  exact u2x2 (d8423 v h) (neg2 b575) b17

theorem d10483 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ v 582 ∨ ¬ v 94 ∨ v 580 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b582 : ¬ v 582 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b580 : ¬ v 580 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b579 : v 579 := u6x3 (d10209 v h) b25 (neg2 b275) b582 (neg2 b94) b580
  exact u2x2 (d8417 v h) (neg2 b579) b25

theorem d10484 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 33 ∨ v 586 ∨ ¬ v 95 ∨ v 584 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b583 : v 583 := u6x5 (d10218 v h) (neg2 b275) b33 b586 (neg2 b95) b584
  exact u2x2 (d8439 v h) (neg2 b583) b33

theorem d10485 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 1 ∨ ¬ v 98 ∨ v 596 ∨ v 598 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b596 : ¬ v 596 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b598 : ¬ v 598 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b595 : v 595 := u6x3 (d10245 v h) (neg2 b275) b1 (neg2 b98) b596 b598
  exact u2x2 (d8413 v h) (neg2 b595) b1

theorem d10486 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 275 ∨ v 602 ∨ v 600 ∨ ¬ v 99 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b600 : ¬ v 600 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b99 : v 99 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b599 : v 599 := u6x5 (d10253 v h) b3 (neg2 b275) b602 b600 (neg2 b99)
  exact u2x2 (d8451 v h) (neg2 b599) b3

theorem d10487 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 17 ∨ ¬ v 100 ∨ v 604 ∨ v 606 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b100 : v 100 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b604 : ¬ v 604 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b603 : v 603 := u6x4 (d10257 v h) (neg2 b275) b17 (neg2 b100) b604 b606
  exact u2x2 (d8424 v h) (neg2 b603) b17

theorem d10488 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 275 ∨ v 610 ∨ v 608 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b608 : ¬ v 608 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b607 : v 607 := u6x5 (d10265 v h) b25 (neg2 b275) b610 b608 (neg2 b101)
  exact u2x2 (d8418 v h) (neg2 b607) b25

theorem d10490 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 444 ∨ ¬ v 476 ∨ ¬ v 207 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b476 : v 476 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b445 : v 445 := u6x0 (d10356 v h) b443 b444 (neg2 b476) (neg2 b207) (neg2 b172)
  exact u4x4 h.g41.c3842 (neg2 b172) (neg2 b207) (neg2 b445) (neg2 b476)

theorem d10491 (v : Nat → Prop) (h : Inputs v) : v 445 ∨ v 443 ∨ ¬ v 507 ∨ ¬ v 243 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : ¬ v 445 := fun z => rejected (Or.inl z)
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u6x2 (d10357 v h) b445 b443 (neg2 b507) (neg2 b243) (neg2 b173)
  exact u4x4 h.g41.c3888 (neg2 b173) (neg2 b243) (neg2 b444) (neg2 b507)

theorem d10492 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 444 ∨ ¬ v 243 ∨ ¬ v 508 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b445 : v 445 := u6x0 (d10358 v h) b443 b444 (neg2 b243) (neg2 b508) (neg2 b173)
  exact u4x4 h.g41.c3891 (neg2 b173) (neg2 b243) (neg2 b445) (neg2 b508)

theorem d10494 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 475 ∨ ¬ v 243 ∨ ¬ v 508 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u6x0 (d10371 v h) b476 b475 (neg2 b243) (neg2 b508) (neg2 b208)
  exact u4x4 h.g42.c3931 (neg2 b208) (neg2 b243) (neg2 b477) (neg2 b508)

theorem d10495 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 475 ∨ ¬ v 243 ∨ ¬ v 208 ∨ ¬ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u6x0 (d10372 v h) b476 b475 (neg2 b243) (neg2 b208) (neg2 b507)
  exact u4x4 h.g42.c3929 (neg2 b208) (neg2 b243) (neg2 b477) (neg2 b507)

theorem d10498 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ ¬ v 136 ∨ ¬ v 374 ∨ ¬ v 68 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : v 411 := u6x2 (d10429 v h) b414 b413 (neg2 b136) (neg2 b374) (neg2 b68)
  exact u4x4 h.g40.c3552 (neg2 b68) (neg2 b136) (neg2 b374) (neg2 b411)

theorem d10499 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 411 ∨ ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 375 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b413 : v 413 := u6x1 (d10430 v h) b414 b411 (neg2 b68) (neg2 b136) (neg2 b375)
  exact u4x4 h.g40.c3556 (neg2 b68) (neg2 b136) (neg2 b375) (neg2 b413)

theorem d10500 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ ¬ v 375 ∨ ¬ v 137 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : v 375 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : v 411 := u6x2 (d10431 v h) b414 b413 (neg2 b375) (neg2 b137) (neg2 b69)
  exact u4x4 h.g40.c3561 (neg2 b69) (neg2 b137) (neg2 b375) (neg2 b411)

theorem d10501 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ ¬ v 374 ∨ ¬ v 69 ∨ ¬ v 137 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : v 374 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b411 : v 411 := u6x2 (d10432 v h) b414 b413 (neg2 b374) (neg2 b69) (neg2 b137)
  exact u4x4 h.g40.c3560 (neg2 b69) (neg2 b137) (neg2 b374) (neg2 b411)

theorem d10503 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 411 ∨ ¬ v 443 ∨ ¬ v 137 ∨ ¬ v 172 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b414 : v 414 := u6x0 (d10434 v h) b413 b411 (neg2 b443) (neg2 b137) (neg2 b172)
  exact u4x4 h.g41.c3721 (neg2 b137) (neg2 b172) (neg2 b414) (neg2 b443)

theorem d10504 (v : Nat → Prop) (h : Inputs v) : v 413 ∨ v 411 ∨ ¬ v 475 ∨ ¬ v 138 ∨ ¬ v 208 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : ¬ v 413 := fun z => rejected (Or.inl z)
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b475 : v 475 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b414 : v 414 := u6x0 (d10436 v h) b413 b411 (neg2 b475) (neg2 b138) (neg2 b208)
  exact u4x4 h.g41.c3770 (neg2 b138) (neg2 b208) (neg2 b414) (neg2 b475)

theorem d10508 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 62 ∨ ¬ v 80 ∨ ¬ v 93 ∨ v 443 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b444 : v 444 := u7x3 (d9508 v h) b20 (neg2 b80) b19 (neg2 b93) (neg2 b62) b443
  exact u3x3 h.g26.c2303 (neg2 b444) (neg2 b62) b20

theorem d10510 (v : Nat → Prop) (h : Inputs v) : v 476 ∨ v 475 ∨ ¬ v 507 ∨ v 208 ∨ v 207 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b476 : ¬ v 476 := fun z => rejected (Or.inl z)
  have b475 : ¬ v 475 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b477 : v 477 := u7x0 (d10374 v h) b476 b475 (neg2 b507) b208 b207 b206
  exact u5x5 (d10316 v h) (neg2 b507) (neg2 b477) b208 b207 b206

end Cached8101.AsymSevenEight
