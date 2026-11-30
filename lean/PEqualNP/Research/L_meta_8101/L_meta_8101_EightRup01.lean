import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup00

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d8049 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u3x3 h.g45.c6400 (neg2 b257) (neg2 b132) b7

theorem d8050 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 9 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr z)
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u3x3 h.g45.c6401 (neg2 b257) (neg2 b136) b9

theorem d8051 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b140 : v 140 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr z)
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u3x3 h.g45.c6402 (neg2 b257) (neg2 b140) b11

theorem d8052 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 13 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr z)
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u3x3 h.g45.c6403 (neg2 b257) (neg2 b144) b13

theorem d8053 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b148 : v 148 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr z)
  have b257 : v 257 := u1x0 (d7537 v h) 
  exact u3x3 h.g45.c6404 (neg2 b257) (neg2 b148) b15

theorem d8054 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g45.c6431 (neg2 b261) (neg2 b117) b3

theorem d8055 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b262 : ¬ v 262 := fun z => rejected (Or.inr z)
  have b263 : ¬ v 263 := u1x0 (d7539 v h) 
  have b264 : ¬ v 264 := u1x0 (d7540 v h) 
  exact u4x4 h.g45.c6462 b261 b262 b263 b264

theorem d8056 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g45.c6464 (neg2 b265) (neg2 b117) b17

theorem d8057 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ v 267 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr z))
  have b268 : ¬ v 268 := u1x0 (d7542 v h) 
  exact u4x4 h.g45.c6495 b265 b266 b267 b268

theorem d8058 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b269 : v 269 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g45.c6497 (neg2 b269) (neg2 b117) b25

theorem d8059 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : v 273 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g46.c6530 (neg2 b273) (neg2 b117) b1

theorem d8060 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ v 275 ∨ v 276 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b65 : v 65 := u1x0 (d7530 v h) 
  exact u5x5 h.g46.c6561 (neg2 b65) b273 b274 b275 b276

theorem d8062 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b281 : v 281 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g46.c6596 (neg2 b281) (neg2 b117) b17

theorem d8063 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b285 : v 285 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g47.c6629 (neg2 b285) (neg2 b117) b25

theorem d8064 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g47.c6687 (neg2 b292) (neg2 b117) b41

theorem d8065 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b295 : v 295 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g47.c6712 (neg2 b295) (neg2 b117) b49

theorem d8066 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b298 : v 298 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g48.c6737 (neg2 b298) (neg2 b117) b57

theorem d8067 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b301 : v 301 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g48.c6762 (neg2 b301) (neg2 b117) b1

theorem d8068 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g48.c6795 (neg2 b305) (neg2 b117) b3

theorem d8069 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b309 : v 309 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g49.c6828 (neg2 b309) (neg2 b117) b17

theorem d8070 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b313 : v 313 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g49.c6861 (neg2 b313) (neg2 b117) b25

theorem d8071 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b320 : v 320 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g50.c6919 (neg2 b320) (neg2 b117) b41

theorem d8072 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : v 323 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g50.c6944 (neg2 b323) (neg2 b117) b49

theorem d8073 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b326 : v 326 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g50.c6969 (neg2 b326) (neg2 b117) b57

theorem d8074 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b329 : v 329 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g50.c6994 (neg2 b329) (neg2 b117) b1

theorem d8075 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b333 : v 333 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g51.c7027 (neg2 b333) (neg2 b117) b3

theorem d8076 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b337 : v 337 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g51.c7060 (neg2 b337) (neg2 b117) b17

theorem d8077 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g52.c7093 (neg2 b341) (neg2 b117) b25

theorem d8078 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b348 : v 348 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g52.c7151 (neg2 b348) (neg2 b117) b41

theorem d8079 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b351 : v 351 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g53.c7176 (neg2 b351) (neg2 b117) b49

theorem d8080 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b354 : v 354 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g53.c7201 (neg2 b354) (neg2 b117) b57

theorem d8081 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b357 : v 357 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g53.c7226 (neg2 b357) (neg2 b117) b1

theorem d8082 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b361 : v 361 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g53.c7259 (neg2 b361) (neg2 b117) b3

theorem d8083 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g54.c7292 (neg2 b365) (neg2 b117) b17

theorem d8084 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b369 : v 369 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g54.c7325 (neg2 b369) (neg2 b117) b25

theorem d8085 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g55.c7383 (neg2 b376) (neg2 b117) b41

theorem d8086 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g55.c7408 (neg2 b379) (neg2 b117) b49

theorem d8087 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr z)
  have b117 : v 117 := u1x0 (d7538 v h) 
  exact u3x3 h.g55.c7433 (neg2 b382) (neg2 b117) b57

theorem d8088 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 24 ∨ ¬ v 56 ∨ v 23 ∨ ¬ v 55 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ v 199 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b13 : ¬ v 13 := u4x0 h.g2.c168 (neg2 b15) (neg2 b55) (neg2 b56)
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b47 : ¬ v 47 := u4x0 h.g8.c728 (neg2 b48) (neg2 b55) (neg2 b56)
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  exact u5x5 h.g43.c5929 b23 b127 b47 b199 (neg2 b252)

theorem d8089 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 55 ∨ ¬ v 1 ∨ ¬ v 275 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 355 ∨ v 199 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b15 : ¬ v 15 := u10x0 (d8088 v h) b24 (neg2 b56) b23 (neg2 b55) (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b48 : v 48 := u5x2 h.g44.c6254 b24 b127 b199 (neg2 b256)
  have b13 : v 13 := u7x0 (d7832 v h) (neg2 b256) b15 b24 (neg2 b275) b355 b5
  have b47 : ¬ v 47 := u4x0 h.g8.c728 (neg2 b48) (neg2 b55) (neg2 b56)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  exact u5x5 h.g43.c5930 b23 b127 b47 b199 b63

theorem d8091 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 234 ∨ v 15 ∨ v 56 ∨ v 23 ∨ ¬ v 55 ∨ v 54 ∨ ¬ v 1 ∨ v 53 ∨ ¬ v 57 ∨ v 199 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b67 : v 67 := u5x3 h.g19.c2486 b49 b53 b54 b56
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b11 : v 11 := u4x1 (d7894 v h) (neg2 b67) b5 b15
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b22 : v 22 := u5x0 h.g42.c5611 b127 b46 b54 b62
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d8092 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 56 ∨ v 23 ∨ ¬ v 55 ∨ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ v 53 ∨ ¬ v 57 ∨ v 383 ∨ v 199 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b13 : ¬ v 13 := u13x0 (d8091 v h) b234 b15 b56 b23 (neg2 b55) b54 (neg2 b1) b53 (neg2 b57) b199 b59 b5
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b74 : v 74 := u4x0 (d7879 v h) b13 b5 b15
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  exact u4x4 h.g33.c4095 (neg2 b252) b249 b250 b251

theorem d8093 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 64 ∨ v 56 ∨ ¬ v 55 ∨ v 54 ∨ v 53 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b49 : v 49 := u5x0 h.g19.c2486 b53 b54 b67 b56
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  exact u5x5 h.g21.c2916 b59 b73 (neg2 b94) b63 b64

theorem d8094 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 62 ∨ ¬ v 96 ∨ ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  exact u5x5 h.g21.c2924 b59 b73 b62 b63 (neg2 b96)

theorem d8095 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 250 ∨ v 56 ∨ v 180 ∨ ¬ v 55 ∨ v 54 ∨ ¬ v 1 ∨ ¬ v 275 ∨ v 53 ∨ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b76 : ¬ v 76 := u3x1 h.g32.c4090 (neg2 b251) b23
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b49 : ¬ v 49 := u8x0 (d8094 v h) b62 (neg2 b96) (neg2 b55) (neg2 b57) (neg2 b51) b59 (neg2 b19)
  have b67 : v 67 := u5x3 h.g19.c2486 b49 b53 b54 b56
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d8096 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b1 : v 1 := u3x2 h.g46.c6546 (neg2 b275) (neg2 b189)
  have b54 : ¬ v 54 := u8x0 (d7831 v h) (neg2 b275) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b55 : v 55 := u15x0 (d7843 v h) b54 (neg2 b275) b53 b43 b383 (neg2 b51) b355 b199 (neg2 b189) b327 b59 b358 b5 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b56 : ¬ v 56 := u10x0 (d8089 v h) (neg2 b55) (neg2 b1) (neg2 b275) (neg2 b57) (neg2 b51) b355 b199 b5 (neg2 b19)
  have b15 : v 15 := u13x0 (d8092 v h) b56 b23 (neg2 b55) b54 (neg2 b1) (neg2 b275) b53 (neg2 b57) b383 b199 b59 b5
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b94 : ¬ v 94 := u11x0 (d8093 v h) b64 b56 (neg2 b55) b54 b53 (neg2 b57) (neg2 b51) b59 b5 (neg2 b19)
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b13 : v 13 := u16x0 (d8095 v h) b250 b56 b180 (neg2 b55) b54 (neg2 b1) (neg2 b275) b53 b43 (neg2 b57) (neg2 b51) b59 (neg2 b163) b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b67 : v 67 := u5x3 h.g19.c2486 b49 b53 b54 b56
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g1.c140 (neg2 b13) (neg2 b15) (neg2 b47)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b24 : v 24 := u5x0 h.g44.c6255 b127 b48 b199 b64
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b17 : ¬ v 17 := u4x2 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b24)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  exact u4x4 h.g55.c7406 (neg2 b88) b376 b377 b378

theorem d8097 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 235 ∨ v 234 ∨ v 56 ∨ v 23 ∨ ¬ v 55 ∨ v 54 ∨ ¬ v 1 ∨ v 53 ∨ ¬ v 57 ∨ v 199 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b15 : v 15 := u13x2 (d8091 v h) (neg2 b13) b234 b56 b23 (neg2 b55) b54 (neg2 b1) b53 (neg2 b57) b199 b59 b5
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g1.c140 (neg2 b13) (neg2 b15) (neg2 b47)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b24 : v 24 := u5x0 h.g44.c6255 b127 b48 b199 b64
  exact u4x4 h.g0.c35 (neg2 b1) (neg2 b15) (neg2 b17) (neg2 b24)

theorem d8098 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 62 ∨ ¬ v 11 ∨ ¬ v 88 ∨ v 187 ∨ v 56 ∨ v 49 ∨ ¬ v 1 ∨ v 199 ∨ ¬ v 189 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b46 : v 46 := u5x2 h.g42.c5605 b22 b127 b199 b62
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  have b186 : v 186 := u5x2 h.g28.c3689 (neg2 b189) b185 b187 b188
  have b256 : v 256 := u2x1 h.g55.c7398 (neg2 b378)
  have b90 : v 90 := u2x1 h.g28.c3665 (neg2 b186)
  have b325 : ¬ v 325 := u3x0 h.g50.c6966 (neg2 b256) b56
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d8099 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 49 ∨ v 23 ∨ ¬ v 55 ∨ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 43 ∨ v 199 ∨ ¬ v 189 ∨ v 59 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b67 : v 67 := u5x3 h.g19.c2486 b49 b53 b54 b56
  have b91 : ¬ v 91 := u5x3 h.g19.c2489 b49 b53 b54 b56
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b13 : ¬ v 13 := u13x0 (d8097 v h) b235 b234 b56 b23 (neg2 b55) b54 (neg2 b1) b53 (neg2 b57) b199 b59 b5
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b76 : ¬ v 76 := u3x1 h.g30.c3858 (neg2 b215) b23
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b22 : v 22 := u11x0 (d8098 v h) b62 (neg2 b11) (neg2 b88) b187 b56 b49 (neg2 b1) b199 (neg2 b189) b127
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b75 : v 75 := u5x3 h.g21.c2917 b59 b73 b62 b76
  exact u5x5 h.g52.c7091 (neg2 b75) b337 b338 b339 b340

theorem d8100 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 24 ∨ ¬ v 56 ∨ v 23 ∨ ¬ v 55 ∨ v 199 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  exact u4x4 h.g8.c728 (neg2 b47) (neg2 b48) (neg2 b55) (neg2 b56)

theorem d8101 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 81 ∨ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b233 : v 233 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b160 : v 160 := u7x2 (d7805 v h) (neg2 b233) b81 b59 (neg2 b163) b35 b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  exact u3x3 h.g22.c3140 (neg2 b106) (neg2 b86) b43

theorem d8102 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 158 ∨ ¬ v 9 ∨ v 24 ∨ v 49 ∨ v 23 ∨ v 54 ∨ v 53 ∨ v 43 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b232 : v 232 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b86 : ¬ v 86 := u3x1 h.g31.c3969 (neg2 b232) b43
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b21 : v 21 := u5x1 h.g12.c1336 b17 b66 b23 b24
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b2 : ¬ v 2 := u4x0 h.g0.c38 (neg2 b9) (neg2 b18) (neg2 b21)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : v 68 := u5x4 h.g19.c2484 b49 b53 b54 b67
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d8103 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 382 ∨ v 24 ∨ v 49 ∨ v 54 ∨ v 53 ∨ v 383 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b234 : v 234 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inl z))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b68 : ¬ v 68 := u3x1 h.g31.c3980 (neg2 b234) b5
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b67 : v 67 := u5x3 h.g19.c2484 b49 b53 b54 b68
  have b91 : ¬ v 91 := u5x3 h.g19.c2487 b49 b53 b54 b68
  have b220 : v 220 := u2x1 h.g56.c7448 (neg2 b384)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b218 : v 218 := u4x2 h.g30.c3888 (neg2 b220) b217 b219
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : ¬ v 74 := u3x1 h.g30.c3875 (neg2 b218) b24
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d8104 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 55 ∨ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b275 : ¬ v 275 := u7x0 (d8096 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b56 : v 56 := u13x0 (d8099 v h) b49 b23 (neg2 b55) b54 (neg2 b1) b53 b43 b199 (neg2 b189) b59 (neg2 b163) b5
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b235 : v 235 := u7x0 (d8100 v h) b24 (neg2 b56) b23 (neg2 b55) b199 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b208 : ¬ v 208 := u8x0 (d7804 v h) (neg2 b136) b61 (neg2 b235) b383 b355 b327 b231
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b290 : ¬ v 290 := u2x0 h.g47.c6669 b208
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b233 : ¬ v 233 := u7x0 (d8101 v h) b81 b43 b59 (neg2 b163) b35 b5
  have b234 : ¬ v 234 := u8x0 (d8103 v h) b382 b24 b49 b54 b53 b383 b5
  have b232 : v 232 := u5x2 h.g31.c3987 (neg2 b235) b231 b233 b234
  have b17 : v 17 := u13x1 (d8102 v h) (neg2 b232) (neg2 b18) (neg2 b158) (neg2 b9) b24 b49 b23 b54 b53 b43 b59 b5
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  exact u5x5 h.g35.c4437 b2 b34 (neg2 b158) b50 b58

theorem d8105 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b49 : v 49 := u10x0 (d8104 v h) (neg2 b55) b54 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b63 : ¬ v 63 := u4x3 h.g9.c762 (neg2 b49) (neg2 b55) (neg2 b57)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b41 : ¬ v 41 := u4x0 h.g8.c706 (neg2 b47) (neg2 b49) (neg2 b55)
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8106 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 72 ∨ v 4 ∨ ¬ v 6 ∨ v 24 ∨ ¬ v 56 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 189 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b64 : ¬ v 64 := u4x3 h.g9.c763 (neg2 b49) (neg2 b56) (neg2 b57)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b41 : ¬ v 41 := u4x0 h.g8.c707 (neg2 b48) (neg2 b49) (neg2 b56)
  have b364 : v 364 := u5x4 h.g54.c7290 (neg2 b72) b361 b362 b363
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  exact u3x3 h.g54.c7284 (neg2 b364) (neg2 b230) b4

theorem d8107 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b55 : ¬ v 55 := u9x0 (d8105 v h) b54 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b56 : v 56 := u9x0 (d7837 v h) b55 b54 b53 (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b275 : ¬ v 275 := u7x0 (d8096 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b208 : ¬ v 208 := u8x0 (d7804 v h) (neg2 b136) b61 (neg2 b235) b383 b355 b327 b231
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b290 : ¬ v 290 := u2x0 h.g47.c6669 b208
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b72 : v 72 := u5x4 h.g19.c2571 b50 b53 b54 b55
  have b233 : ¬ v 233 := u7x0 (d8101 v h) b81 b43 b59 (neg2 b163) b35 b5
  have b49 : ¬ v 49 := u11x0 (d8106 v h) (neg2 b72) b4 (neg2 b6) b24 (neg2 b56) (neg2 b57) (neg2 b51) b199 (neg2 b189) b127
  have b68 : v 68 := u5x4 h.g19.c2490 b49 b53 b54 b55
  have b234 : ¬ v 234 := u8x0 (d8103 v h) b382 b24 b49 b54 b53 b383 b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b232 : v 232 := u5x2 h.g31.c3987 (neg2 b235) b231 b233 b234
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b160 : ¬ v 160 := u3x0 h.g26.c3506 (neg2 b94) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d8108 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 157 ∨ v 4 ∨ ¬ v 158 ∨ v 50 ∨ ¬ v 18 ∨ v 188 ∨ v 162 ∨ v 185 ∨ ¬ v 1 ∨ v 43 ∨ ¬ v 189 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b106 : ¬ v 106 := u3x0 h.g22.c3140 (neg2 b86) b43
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b186 : ¬ v 186 := u2x0 h.g28.c3665 b90
  have b154 : v 154 := u5x1 h.g26.c3490 (neg2 b158) b155 b156 b157
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b17 : v 17 := u3x2 h.g28.c3676 (neg2 b187) (neg2 b75)
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d8109 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 115 ∨ v 114 ∨ ¬ v 6 ∨ ¬ v 158 ∨ ¬ v 72 ∨ v 50 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 1 ∨ ¬ v 57 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u8x2 (d7819 v h) (neg2 b17) (neg2 b6) b235 (neg2 b1) b199 b127 (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b34 : v 34 := u5x1 h.g35.c4437 b2 (neg2 b158) b50 b58
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d8110 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 72 ∨ ¬ v 18 ∨ v 188 ∨ v 185 ∨ ¬ v 68 ∨ ¬ v 48 ∨ v 235 ∨ ¬ v 1 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b87 : v 87 := u14x0 (d8108 v h) b157 b4 (neg2 b158) b50 (neg2 b18) b188 b162 b185 (neg2 b1) b43 (neg2 b189) (neg2 b163) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b17 : ¬ v 17 := u14x0 (d8109 v h) b115 b114 (neg2 b6) (neg2 b158) (neg2 b72) b50 (neg2 b18) b235 (neg2 b1) (neg2 b57) b199 b127 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b64 : ¬ v 64 := u4x3 h.g8.c735 (neg2 b41) (neg2 b48) (neg2 b57)
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b75 : ¬ v 75 := u3x1 h.g28.c3676 (neg2 b187) b17
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b62 : v 62 := u5x2 h.g21.c2919 b59 b73 b75 b64
  exact u4x4 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57) (neg2 b62)

theorem d8111 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 49 ∨ v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : ¬ v 55 := u9x0 (d8105 v h) b54 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b92 : ¬ v 92 := u5x4 h.g19.c2491 b49 b53 b54 b55
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b68 : v 68 := u5x4 h.g19.c2490 b49 b53 b54 b55
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b56 : v 56 := u9x0 (d7837 v h) b55 b54 b53 (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b235 : ¬ v 235 := u9x0 (d8107 v h) b54 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b72 : v 72 := u5x4 h.g19.c2571 b50 b53 b54 b55
  have b262 : ¬ v 262 := u14x0 (d8110 v h) (neg2 b72) (neg2 b18) b188 b185 (neg2 b68) (neg2 b48) b235 (neg2 b1) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b26 : v 26 := u5x0 h.g36.c4581 (neg2 b122) b42 b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d8112 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 48 ∨ v 235 ∨ v 362 ∨ ¬ v 56 ∨ v 55 ∨ v 54 ∨ ¬ v 1 ∨ v 275 ∨ v 53 ∨ v 199 ∨ v 59 ∨ v 274 ∨ ¬ v 163 ∨ v 35 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b50 : ¬ v 50 := u4x2 h.g8.c713 (neg2 b42) (neg2 b48) (neg2 b56)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b72 : v 72 := u5x4 h.g19.c2571 b50 b53 b54 b55
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b15 : ¬ v 15 := u4x1 h.g1.c125 (neg2 b2) (neg2 b42) (neg2 b48)
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  have b6 : ¬ v 6 := u8x1 (d7819 v h) (neg2 b17) (neg2 b2) b235 (neg2 b1) b199 b127 (neg2 b19)
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  exact u3x3 h.g54.c7276 (neg2 b363) (neg2 b194) b4

theorem d8113 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b275 : ¬ v 275 := u7x0 (d8096 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b55 : ¬ v 55 := u9x0 (d8105 v h) b54 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b56 : v 56 := u9x0 (d7837 v h) b55 b54 b53 (neg2 b57) (neg2 b51) b199 b127 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b235 : ¬ v 235 := u9x0 (d8107 v h) b54 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  have b18 : v 18 := u17x0 (d8112 v h) (neg2 b48) b235 b362 (neg2 b56) b55 b54 (neg2 b1) b275 b53 b199 b59 b274 (neg2 b163) b35 b127 (neg2 b19)
  have b49 : v 49 := u10x1 (d8111 v h) (neg2 b18) b54 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b41 : ¬ v 41 := u4x0 h.g8.c707 (neg2 b48) (neg2 b49) (neg2 b56)
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d8114 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 55 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b54 : v 54 := u8x0 (d8113 v h) (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b56 : v 56 := u11x2 (d7821 v h) b235 b55 (neg2 b54) (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c727 (neg2 b46) (neg2 b54) (neg2 b56)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d8116 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 6 ∨ v 37 ∨ v 61 ∨ v 53 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x0 h.g40.c5280 b127 b45 b199 b61
  have b10 : v 10 := u5x0 h.g40.c5259 b37 b45 b53 b61
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b19) (neg2 b21)

theorem d8117 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b275 : ¬ v 275 := u7x0 (d8096 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b37 : ¬ v 37 := u4x3 h.g1.c88 (neg2 b1) (neg2 b9) (neg2 b33)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b45 : v 45 := u8x0 (d8116 v h) (neg2 b6) b37 b61 b53 b199 b127 (neg2 b19)
  have b41 : ¬ v 41 := u4x2 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b45)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d8118 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b54 : v 54 := u8x0 (d8113 v h) (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b235 : ¬ v 235 := u8x0 (d8117 v h) (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b55 : v 55 := u9x1 (d8114 v h) b235 (neg2 b1) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b47 : ¬ v 47 := u4x1 h.g8.c726 (neg2 b46) (neg2 b54) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d8121 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 55 ∨ v 235 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b41 : ¬ v 41 := u4x0 h.g8.c706 (neg2 b47) (neg2 b49) (neg2 b55)
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d8123 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 55 ∨ v 235 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  exact u7x7 (d8100 v h) b235 b24 (neg2 b56) b23 (neg2 b55) b199 b127

theorem d8126 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 1 ∨ v 43 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d8127 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 68 ∨ ¬ v 116 ∨ v 67 ∨ v 235 ∨ ¬ v 244 ∨ v 185 ∨ v 53 ∨ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 189 ∨ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b161 : v 161 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b95 : ¬ v 95 := u3x1 h.g26.c3514 (neg2 b161) b59
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b92 : ¬ v 92 := u3x1 h.g32.c4044 (neg2 b243) b53
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b75 : v 75 := u5x3 h.g21.c2917 b59 b73 b62 b76
  exact u3x3 h.g28.c3676 (neg2 b187) (neg2 b75) b17

theorem d8128 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b1 : ¬ v 1 := u7x0 (d8118 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u6x0 (d8126 v h) b1 b43 (neg2 b163) b35 b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b276 : v 276 := u4x1 (d7787 v h) b1 (neg2 b189) b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u3x1 h.g23.c3218 (neg2 b116) b1
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b161 : ¬ v 161 := u16x0 (d8127 v h) b68 (neg2 b116) b67 b235 (neg2 b244) b185 b53 b43 (neg2 b57) (neg2 b51) b199 (neg2 b189) b59 b5 (neg2 b19)
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b66 : ¬ v 66 := u3x1 h.g26.c3500 (neg2 b160) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3140 (neg2 b86) b43
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u3x2 h.g26.c3501 (neg2 b160) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d8129 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b1 : ¬ v 1 := u7x0 (d8118 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u6x0 (d8126 v h) b1 b43 (neg2 b163) b35 b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b276 : v 276 := u4x1 (d7787 v h) b1 (neg2 b189) b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b91 : ¬ v 91 := u3x1 h.g32.c4036 (neg2 b242) b53
  have b46 : v 46 := u5x2 h.g18.c2268 b43 b73 b75 (neg2 b88)
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b76 : v 76 := u5x4 h.g21.c2917 b59 b73 b62 b75
  exact u3x3 h.g28.c3684 (neg2 b188) (neg2 b76) b17

theorem d8130 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b1 : ¬ v 1 := u7x0 (d8118 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b276 : v 276 := u4x1 (d7787 v h) b1 (neg2 b189) b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b67 : ¬ v 67 := u6x0 (d8126 v h) b1 b43 (neg2 b163) b35 b5
  have b116 : ¬ v 116 := u7x0 (d8128 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b115 : ¬ v 115 := u7x0 (d8129 v h) b53 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b66 : ¬ v 66 := u3x1 h.g23.c3202 (neg2 b114) b1
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b160 : ¬ v 160 := u3x0 h.g26.c3504 (neg2 b82) b35
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b34 : v 34 := u3x2 h.g22.c3106 (neg2 b102) (neg2 b82)
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b241 : v 241 := u4x1 h.g32.c4045 (neg2 b244) b242 b243
  have b21 : v 21 := u5x1 h.g12.c1328 b17 b66 b67 b68
  have b94 : v 94 := u2x1 h.g32.c4021 (neg2 b241)
  have b37 : v 37 := u3x2 h.g32.c4026 (neg2 b241) (neg2 b82)
  have b58 : v 58 := u3x2 h.g22.c3109 (neg2 b102) (neg2 b94)
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  exact u7x7 (d7605 v h) b199 b235 b127 b17 (neg2 b58) b18 (neg2 b57)

theorem d8131 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 45 ∨ v 235 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b41 : ¬ v 41 := u4x0 h.g8.c704 (neg2 b45) (neg2 b49) (neg2 b53)
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d8132 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 185 ∨ v 235 ∨ ¬ v 75 ∨ ¬ v 162 ∨ v 67 ∨ v 21 ∨ v 43 ∨ ¬ v 57 ∨ v 199 ∨ ¬ v 189 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b66 : v 66 := u5x2 h.g12.c1328 b17 b21 b67 b68
  have b74 : ¬ v 74 := u5x2 h.g12.c1337 b17 b21 b67 b68
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  have b63 : ¬ v 63 := u4x3 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57)
  have b76 : v 76 := u5x4 h.g21.c2905 b59 b73 b74 b63
  have b64 : v 64 := u5x4 h.g21.c2961 b59 b61 b74 b63
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b186 : v 186 := u5x2 h.g28.c3689 (neg2 b189) b185 b187 b188
  have b1 : v 1 := u3x2 h.g28.c3666 (neg2 b186) (neg2 b66)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  exact u4x4 (d7888 v h) (neg2 b66) b13 b5 b15

theorem d8133 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 57 ∨ v 199 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  exact u5x5 h.g35.c4467 b18 b127 b42 b199 b58

theorem d8136 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 70 ∨ v 68 ∨ v 67 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d8138 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 122 ∨ ¬ v 194 ∨ v 95 ∨ ¬ v 102 ∨ v 96 ∨ v 299 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d8139 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 107 ∨ ¬ v 162 ∨ v 67 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u6x0 (d8130 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b49 : ¬ v 49 := u7x0 (d8131 v h) (neg2 b45) b235 (neg2 b53) (neg2 b51) b199 (neg2 b19)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b17 : v 17 := u13x0 (d8132 v h) b185 b235 (neg2 b75) (neg2 b162) b67 b21 b43 (neg2 b57) b199 (neg2 b189) b59 b5
  have b6 : ¬ v 6 := u8x0 (d8136 v h) (neg2 b17) (neg2 b70) b68 b67 (neg2 b53) (neg2 b51) (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b58 : v 58 := u7x0 (d8138 v h) (neg2 b122) (neg2 b194) b95 (neg2 b102) b96 b299
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b50 : ¬ v 50 := u4x2 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g5.c464 (neg2 b19) (neg2 b22) (neg2 b51)
  have b118 : v 118 := u5x1 h.g23.c3258 (neg2 b122) b119 b120 b121
  have b69 : v 69 := u5x1 h.g19.c2511 b50 b54 b71 b72
  exact u3x3 h.g23.c3228 (neg2 b118) (neg2 b69) b4

theorem d8140 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 162 ∨ v 67 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u6x0 (d8130 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b235 : v 235 := u9x0 (d8139 v h) (neg2 b107) (neg2 b162) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b232 : v 232 := u5x2 h.g31.c3987 (neg2 b235) b231 b233 b234
  have b66 : ¬ v 66 := u3x1 h.g31.c3964 (neg2 b232) b5
  have b6 : v 6 := u3x2 h.g31.c3965 (neg2 b232) (neg2 b70)
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  exact u8x8 (d8136 v h) (neg2 b6) (neg2 b17) (neg2 b70) b68 b67 (neg2 b53) (neg2 b51) (neg2 b19)

theorem d8141 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 106 ∨ v 68 ∨ v 67 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : v 17 := u5x0 h.g12.c1337 b21 (neg2 b74) b67 b68
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  exact u8x8 (d8136 v h) (neg2 b6) (neg2 b17) (neg2 b70) b68 b67 (neg2 b53) (neg2 b51) (neg2 b19)

theorem d8142 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 101 ∨ v 241 ∨ v 94 ∨ v 96 ∨ ¬ v 57 ∨ ¬ v 189 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b58 : v 58 := u3x2 h.g22.c3101 (neg2 b101) (neg2 b93)
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b1 : ¬ v 1 := u4x0 h.g2.c169 (neg2 b2) (neg2 b57) (neg2 b58)
  exact u4x4 (d7787 v h) b1 b276 (neg2 b189) b274

theorem d8143 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 122 ∨ v 72 ∨ ¬ v 69 ∨ v 119 ∨ ¬ v 17 ∨ ¬ v 74 ∨ v 121 ∨ v 21 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b71 : v 71 := u5x3 h.g12.c1418 b18 b21 (neg2 b74) b72
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  exact u5x5 h.g23.c3258 (neg2 b122) b118 b119 b120 b121

theorem d8144 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 67 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u6x0 (d8130 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b107 : ¬ v 107 := u8x0 (d8140 v h) (neg2 b162) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b17 : v 17 := u5x0 h.g12.c1337 b21 (neg2 b74) b67 b68
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b70 : ¬ v 70 := u7x0 (d8141 v h) (neg2 b106) b68 b67 (neg2 b53) (neg2 b51) (neg2 b19)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b95 : v 95 := u8x0 (d8142 v h) (neg2 b101) b241 b94 b96 (neg2 b57) (neg2 b189) b274
  have b58 : ¬ v 58 := u10x0 (d8143 v h) (neg2 b122) b72 (neg2 b69) b119 (neg2 b17) (neg2 b74) b121 b21 (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d8145 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b34 : v 34 := u3x2 h.g22.c3098 (neg2 b101) (neg2 b81)
  exact u4x4 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b33) (neg2 b34)

theorem d8146 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 45 ∨ v 235 ∨ ¬ v 68 ∨ ¬ v 33 ∨ ¬ v 1 ∨ v 241 ∨ v 242 ∨ v 172 ∨ ¬ v 57 ∨ ¬ v 266 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  have b37 : ¬ v 37 := u4x1 h.g7.c620 (neg2 b33) (neg2 b41) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b208 : ¬ v 208 := u5x3 h.g40.c5157 b9 b37 b153 b61
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d8147 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 116 ∨ v 67 ∨ ¬ v 53 ∨ v 43 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 189 ∨ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b161 : v 161 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b95 : ¬ v 95 := u3x1 h.g26.c3514 (neg2 b161) b59
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b101 : ¬ v 101 := u2x0 (d8145 v h) (neg2 b113)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b68 : v 68 := u7x2 (d8141 v h) (neg2 b70) (neg2 b106) b67 (neg2 b53) (neg2 b51) (neg2 b19)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b17 : v 17 := u12x0 (d8146 v h) (neg2 b45) b235 (neg2 b68) (neg2 b33) (neg2 b1) b241 b242 b172 (neg2 b57) (neg2 b266) b199
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b158 : ¬ v 158 := u5x2 h.g35.c4437 b2 b34 b50 b58
  exact u4x4 (d7969 v h) b230 b3 (neg2 b189) b158

theorem d8148 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 6 ∨ ¬ v 70 ∨ v 66 ∨ v 67 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b17 : v 17 := u5x0 h.g12.c1328 b21 b66 b67 b68
  exact u8x8 (d8136 v h) (neg2 b6) (neg2 b17) (neg2 b70) b68 b67 (neg2 b53) (neg2 b51) (neg2 b19)

theorem d8149 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 67 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b162 : ¬ v 162 := u7x0 (d8144 v h) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u6x0 (d8130 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b161 : ¬ v 161 := u13x0 (d8147 v h) b116 b67 (neg2 b53) b43 (neg2 b57) (neg2 b51) b199 (neg2 b189) b59 b35 b5 (neg2 b19)
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b82 : ¬ v 82 := u3x1 h.g26.c3504 (neg2 b160) b35
  have b94 : ¬ v 94 := u3x1 h.g26.c3506 (neg2 b160) b59
  have b66 : ¬ v 66 := u3x1 h.g26.c3500 (neg2 b160) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3140 (neg2 b86) b43
  have b232 : ¬ v 232 := u3x0 h.g31.c3969 (neg2 b86) b43
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b6 : v 6 := u3x2 h.g26.c3501 (neg2 b160) (neg2 b70)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b1 : v 1 := u2x1 (d7937 v h) (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b68 : v 68 := u8x0 (d8148 v h) (neg2 b6) (neg2 b70) b66 b67 (neg2 b53) (neg2 b51) (neg2 b19)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b17 : v 17 := u12x0 (d8146 v h) (neg2 b45) b235 (neg2 b68) (neg2 b33) (neg2 b1) b241 b242 b172 (neg2 b57) (neg2 b266) b199
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b2 : ¬ v 2 := u8x2 (d7819 v h) (neg2 b17) (neg2 b6) b235 (neg2 b1) b199 b127 (neg2 b19)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : v 41 := u5x2 h.g33.c4143 b3 b122 (neg2 b189) b230
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  exact u4x4 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d8150 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 234 ∨ ¬ v 116 ∨ v 67 ∨ ¬ v 53 ∨ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b68 : v 68 := u8x0 (d8148 v h) (neg2 b6) (neg2 b70) b66 b67 (neg2 b53) (neg2 b51) (neg2 b19)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b49 : ¬ v 49 := u7x0 (d8131 v h) (neg2 b45) b235 (neg2 b53) (neg2 b51) b199 (neg2 b19)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8151 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 66 ∨ ¬ v 102 ∨ v 241 ∨ ¬ v 1 ∨ ¬ v 68 ∨ ¬ v 2 ∨ v 234 ∨ ¬ v 84 ∨ v 162 ∨ v 67 ∨ v 21 ∨ v 43 ∨ v 199 ∨ ¬ v 189 ∨ v 59 ∨ v 373 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b24 : v 24 := u5x4 h.g12.c1330 b17 b21 b66 b67
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b95 : ¬ v 95 := u3x1 h.g26.c3514 (neg2 b161) b59
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b375 : ¬ v 375 := u2x0 h.g55.c7373 b256
  have b33 : ¬ v 33 := u12x4 (d8146 v h) b17 (neg2 b45) b235 (neg2 b68) (neg2 b1) b241 b242 b172 (neg2 b57) (neg2 b266) b199
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  exact u3x3 h.g55.c7366 (neg2 b374) (neg2 b189) b33

theorem d8152 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 232 ∨ ¬ v 102 ∨ ¬ v 6 ∨ ¬ v 1 ∨ ¬ v 2 ∨ v 234 ∨ v 162 ∨ v 43 ∨ v 199 ∨ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b17 : ¬ v 17 := u8x0 (d7819 v h) (neg2 b6) (neg2 b2) b235 (neg2 b1) b199 b127 (neg2 b19)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  exact u3x3 h.g22.c3107 (neg2 b102) (neg2 b86) b42

theorem d8153 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 241 ∨ ¬ v 6 ∨ ¬ v 1 ∨ ¬ v 68 ∨ ¬ v 2 ∨ v 234 ∨ ¬ v 84 ∨ v 162 ∨ v 67 ∨ v 21 ∨ v 43 ∨ v 199 ∨ ¬ v 189 ∨ v 59 ∨ v 373 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b107 : ¬ v 107 := u14x0 (d8152 v h) b232 (neg2 b102) (neg2 b6) (neg2 b1) (neg2 b2) b234 b162 b43 b199 b59 (neg2 b163) b5 (neg2 b19)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  exact u19x19 (d8151 v h) (neg2 b106) b66 (neg2 b102) b241 (neg2 b1) (neg2 b68) (neg2 b2) b234 (neg2 b84) b162 b67 b21 b43 b199 (neg2 b189) b59 b373 (neg2 b163) b5

theorem d8154 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 68 ∨ v 234 ∨ ¬ v 116 ∨ v 162 ∨ v 67 ∨ ¬ v 53 ∨ v 43 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 189 ∨ v 59 ∨ v 373 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : v 1 := u3x2 h.g23.c3218 (neg2 b116) (neg2 b68)
  have b2 : v 2 := u12x0 (d8150 v h) b234 (neg2 b116) b67 (neg2 b53) b43 (neg2 b51) b199 b59 (neg2 b163) b5 (neg2 b19)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b241 : ¬ v 241 := u4x0 (d7786 v h) b10 b59 b105
  have b102 : ¬ v 102 := u19x0 (d8153 v h) b241 (neg2 b6) (neg2 b1) (neg2 b68) (neg2 b2) b234 (neg2 b84) b162 b67 b21 b43 b199 (neg2 b189) b59 b373 (neg2 b163) b5 (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b17 : ¬ v 17 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b19)
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b95 : ¬ v 95 := u3x1 h.g26.c3514 (neg2 b161) b59
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b96 : v 96 := u8x4 (d8142 v h) b95 (neg2 b101) b241 b94 (neg2 b57) (neg2 b189) b274
  have b75 : ¬ v 75 := u3x1 h.g28.c3676 (neg2 b187) b17
  have b41 : v 41 := u3x2 h.g28.c3679 (neg2 b187) (neg2 b87)
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  exact u5x5 h.g21.c2918 b59 b73 b62 b75 (neg2 b96)

theorem d8155 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 6 ∨ v 162 ∨ v 43 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d8156 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 67 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b53 : v 53 := u6x0 (d8130 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b116 : v 116 := u7x0 (d8149 v h) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b2 : v 2 := u12x0 (d8150 v h) b234 (neg2 b116) b67 (neg2 b53) b43 (neg2 b51) b199 b59 (neg2 b163) b5 (neg2 b19)
  have b162 : ¬ v 162 := u7x0 (d8144 v h) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b1 : v 1 := u3x2 h.g23.c3218 (neg2 b116) (neg2 b68)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b6 : ¬ v 6 := u16x0 (d8154 v h) (neg2 b68) b234 (neg2 b116) b162 b67 (neg2 b53) b43 (neg2 b51) b199 (neg2 b189) b59 b373 (neg2 b163) b5 (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b328 : ¬ v 328 := u3x0 h.g50.c6986 (neg2 b194) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d8157 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 194 ∨ v 383 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b382 : ¬ v 382 := u3x0 h.g55.c7434 (neg2 b122) b58
  exact u4x4 h.g56.c7456 (neg2 b96) b382 b383 b384

theorem d8158 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 68 ∨ v 162 ∨ v 67 ∨ v 21 ∨ v 43 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  have b70 : ¬ v 70 := u6x0 (d8155 v h) b6 b162 b43 (neg2 b163) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b17 : v 17 := u5x0 h.g12.c1337 b21 (neg2 b74) b67 b68
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b95 : ¬ v 95 := u3x1 h.g26.c3514 (neg2 b161) b59
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b96 : v 96 := u8x4 (d8142 v h) b95 (neg2 b101) b241 b94 (neg2 b57) (neg2 b189) b274
  have b58 : v 58 := u5x0 (d8157 v h) (neg2 b96) (neg2 b122) (neg2 b194) b383
  have b18 : ¬ v 18 := u4x1 h.g5.c477 (neg2 b17) (neg2 b57) (neg2 b58)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b72 : v 72 := u5x4 h.g12.c1418 b18 b21 (neg2 b74) b71
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  exact u5x5 h.g23.c3258 (neg2 b122) b118 b119 b120 b121

theorem d8160 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 19 ∨ v 68 ∨ v 67 ∨ ¬ v 53 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u8x2 (d8136 v h) (neg2 b6) (neg2 b17) b68 b67 (neg2 b53) (neg2 b51) (neg2 b19)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : v 101 := u2x0 (d7933 v h) b102
  exact u2x2 h.g22.c3094 (neg2 b101) b69

theorem d8162 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b53 : v 53 := u6x0 (d8130 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b162 : ¬ v 162 := u7x0 (d8144 v h) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b116 : v 116 := u7x0 (d8149 v h) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b68 : ¬ v 68 := u7x0 (d8156 v h) b67 b59 (neg2 b163) b35 b5 (neg2 b19)
  have b6 : v 6 := u10x0 (d8158 v h) b68 b162 b67 b21 b43 b59 (neg2 b163) b35 b5
  have b17 : ¬ v 17 := u7x0 (d8160 v h) (neg2 b6) (neg2 b19) b68 b67 (neg2 b53) (neg2 b51)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b66 : v 66 := u5x2 h.g12.c1328 b17 b21 b67 b68
  have b74 : ¬ v 74 := u5x2 h.g12.c1337 b17 b21 b67 b68
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b87 : ¬ v 87 := u5x3 h.g18.c2252 b43 b73 b74 b76
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d8163 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 68 ∨ ¬ v 88 ∨ ¬ v 1 ∨ ¬ v 67 ∨ v 21 ∨ v 43 ∨ ¬ v 57 ∨ v 199 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u5x3 h.g12.c1340 b17 b21 (neg2 b74) b68
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b46 : v 46 := u5x2 h.g18.c2268 b43 b73 b75 (neg2 b88)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b11 : ¬ v 11 := u4x1 h.g1.c117 (neg2 b1) (neg2 b41) (neg2 b46)
  have b62 : ¬ v 62 := u4x3 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b57)
  have b15 : v 15 := u4x3 (d7894 v h) (neg2 b67) b11 b5
  have b64 : v 64 := u5x4 h.g21.c2973 b59 b61 b62 b75
  exact u4x4 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57) (neg2 b64)

theorem d8164 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 17 ∨ v 235 ∨ v 229 ∨ v 68 ∨ v 227 ∨ v 155 ∨ v 66 ∨ ¬ v 74 ∨ ¬ v 1 ∨ ¬ v 67 ∨ ¬ v 53 ∨ ¬ v 57 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 189 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b2 : ¬ v 2 := u8x2 (d7819 v h) (neg2 b17) (neg2 b6) b235 (neg2 b1) b199 b127 (neg2 b19)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b23 : ¬ v 23 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b19)
  have b55 : ¬ v 55 := u4x3 h.g3.c325 (neg2 b6) (neg2 b14) (neg2 b51)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b47 : v 47 := u5x2 h.g43.c5934 b23 b127 b55 b235
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b41 : v 41 := u5x2 h.g33.c4143 b3 b122 (neg2 b189) b230
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b63 : ¬ v 63 := u4x3 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57)
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b11 : v 11 := u5x2 h.g9.c810 b2 b69 b13 b72
  have b62 : v 62 := u5x2 h.g20.c2842 b58 b69 b63 b72
  exact u4x4 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57) (neg2 b62)

theorem d8165 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b199 : ¬ v 199 := u5x3 h.g36.c4678 b5 b35 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b51 : v 51 := u5x3 h.g36.c4681 b5 b35 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b43 : ¬ v 43 := u6x0 (d7812 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b53 : v 53 := u6x0 (d8130 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b67 : v 67 := u6x0 (d8162 v h) b59 (neg2 b163) b35 b5 (neg2 b19)
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b96 : ¬ v 96 := u3x1 h.g26.c3522 (neg2 b162) b59
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b17 : v 17 := u11x0 (d8163 v h) b68 (neg2 b88) (neg2 b1) (neg2 b67) b21 b43 (neg2 b57) b199 b59 b5
  have b6 : ¬ v 6 := u18x0 (d8164 v h) (neg2 b17) b235 b229 b68 b227 b155 b66 (neg2 b74) (neg2 b1) (neg2 b67) (neg2 b53) (neg2 b57) (neg2 b51) b199 (neg2 b189) b127 (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b194 : v 194 := u5x3 h.g37.c4756 b6 b35 (neg2 b163) b59
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b2 : v 2 := u4x2 (d7847 v h) b70 (neg2 b67) b72
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b95 : v 95 := u8x0 (d8142 v h) (neg2 b101) b241 b94 b96 (neg2 b57) (neg2 b189) b274
  have b354 : ¬ v 354 := u3x0 h.g53.c7202 (neg2 b122) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  exact u4x4 h.g53.c7224 (neg2 b95) b354 b355 b356

theorem d8166 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 176 ∨ v 353 ∨ v 186 ∨ ¬ v 189 ∨ ¬ v 1 ∨ v 23 ∨ ¬ v 17 ∨ ¬ v 51 ∨ ¬ v 67 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b54 : ¬ v 54 := u4x3 h.g5.c464 (neg2 b19) (neg2 b22) (neg2 b51)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b175 : v 175 := u4x3 h.g27.c3606 (neg2 b176) b173 b174
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b92 : ¬ v 92 := u3x1 h.g27.c3604 (neg2 b175) b54
  exact u2x2 h.g28.c3681 (neg2 b188) b92

theorem d8167 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 189 ∨ v 84 ∨ ¬ v 1 ∨ v 250 ∨ v 23 ∨ v 95 ∨ v 57 ∨ ¬ v 17 ∨ v 241 ∨ ¬ v 51 ∨ v 82 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 265 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b291 : ¬ v 291 := u2x0 h.g47.c6677 b244
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b266 : ¬ v 266 := u11x0 (d8166 v h) (neg2 b176) b353 b186 (neg2 b189) (neg2 b1) b23 (neg2 b17) (neg2 b51) (neg2 b67) (neg2 b19)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d8168 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 184 ∨ v 43 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : v 184 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b56 : ¬ v 56 := u4x1 h.g9.c774 (neg2 b51) (neg2 b59) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b266 : ¬ v 266 := u3x0 h.g45.c6478 (neg2 b184) b24
  have b235 : v 235 := u5x4 h.g44.c6250 b24 b127 (neg2 b184) b56
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : ¬ v 199 := u5x3 h.g36.c4686 b5 b35 b43 (neg2 b235)
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d8169 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 17 ∨ v 68 ∨ ¬ v 51 ∨ ¬ v 53 ∨ v 66 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  exact u5x5 h.g10.c1090 b3 b10 b66 b14 b68

theorem d8170 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 23 ∨ ¬ v 17 ∨ v 21 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b18 : v 18 := u5x0 h.g12.c1424 b21 (neg2 b74) b23 b72
  have b2 : v 2 := u4x2 (d7847 v h) b70 (neg2 b67) b72
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d8171 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 68 ∨ ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b6 : ¬ v 6 := u8x0 (d8169 v h) (neg2 b17) b68 (neg2 b51) (neg2 b53) b66 (neg2 b59) (neg2 b19)
  have b43 : v 43 := u9x0 (d8170 v h) b6 b23 (neg2 b17) b21 (neg2 b67) (neg2 b163) b35 b5
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  exact u5x5 h.g17.c2147 b41 b45 b66 b47 b68

theorem d8172 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 23 ∨ v 68 ∨ ¬ v 51 ∨ ¬ v 53 ∨ v 66 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2797 b61 b66 b63 b68
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  exact u5x5 h.g17.c2147 b41 b45 b66 b47 b68

theorem d8173 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 162 ∨ ¬ v 1 ∨ ¬ v 57 ∨ v 63 ∨ v 61 ∨ ¬ v 106 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b72 : v 72 := u5x4 h.g20.c2878 b58 b61 b70 b63
  exact u3x3 h.g26.c3517 (neg2 b162) (neg2 b72) b6

theorem d8174 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : ¬ v 17 := u9x0 (d8171 v h) b68 (neg2 b51) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b23 : v 23 := u5x3 h.g12.c1334 b17 b21 b66 b68
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2797 b61 b66 b63 b68
  have b43 : ¬ v 43 := u8x0 (d8172 v h) (neg2 b23) b68 (neg2 b51) (neg2 b53) b66 (neg2 b59) (neg2 b19)
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b6 : v 6 := u8x0 (d8173 v h) (neg2 b162) (neg2 b1) (neg2 b57) b63 b61 (neg2 b106) (neg2 b163)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  exact u5x5 h.g10.c1090 b3 b10 b66 b14 b68

theorem d8175 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 235 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  exact u4x4 (d8017 v h) b17 b235 b41 b49

theorem d8176 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 235 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : ¬ v 48 := u4x1 h.g8.c746 (neg2 b43) (neg2 b59) (neg2 b64)
  have b56 : ¬ v 56 := u4x1 h.g9.c774 (neg2 b51) (neg2 b59) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  exact u5x5 h.g44.c6259 b24 b127 b48 b56 b235

theorem d8177 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b68 : v 68 := u8x0 (d8174 v h) (neg2 b51) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b199 : v 199 := u7x4 (d7808 v h) (neg2 b53) b61 (neg2 b43) (neg2 b51) b127 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b57 : ¬ v 57 := u6x0 (d8175 v h) b235 (neg2 b43) (neg2 b51) (neg2 b59) (neg2 b19)
  have b64 : ¬ v 64 := u7x0 (d8176 v h) b235 (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b63 : v 63 := u5x3 h.g20.c2799 b57 b61 b66 b64
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b55 : ¬ v 55 := u4x1 h.g9.c773 (neg2 b51) (neg2 b59) (neg2 b63)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  exact u5x5 h.g43.c5934 b23 b127 b47 b55 b235

theorem d8178 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 1 ∨ v 331 ∨ v 275 ∨ ¬ v 53 ∨ ¬ v 67 ∨ v 330 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : ¬ v 244 := u3x1 h.g51.c7022 (neg2 b332) b9
  exact u2x2 h.g46.c6553 (neg2 b276) b244

theorem d8179 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 92 ∨ v 380 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  exact u4x4 h.g55.c7431 (neg2 b92) b379 b380 b381

theorem d8180 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 196 ∨ v 380 ∨ ¬ v 225 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b49 : v 49 := u4x0 (d8179 v h) (neg2 b92) b380 (neg2 b225)
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b55 : ¬ v 55 := u9x1 (d8178 v h) (neg2 b49) (neg2 b1) b331 b275 (neg2 b53) (neg2 b67) b330 b274
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b329 : v 329 := u5x1 h.g51.c7025 (neg2 b67) b330 b331 b332
  have b144 : v 144 := u2x1 h.g50.c6993 (neg2 b329)
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b379 : ¬ v 379 := u3x0 h.g55.c7414 (neg2 b144) b55
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  have b256 : v 256 := u2x1 h.g55.c7423 (neg2 b381)
  have b40 : v 40 := u3x2 h.g47.c6684 (neg2 b291) (neg2 b256)
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  exact u4x4 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33) (neg2 b40)

theorem d8186 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 211 ∨ ¬ v 276 ∨ ¬ v 86 ∨ ¬ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  exact u4x4 h.g50.c6942 (neg2 b86) b320 b321 b322

theorem d8187 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 1 ∨ v 199 ∨ v 235 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d8189 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 54 ∨ ¬ v 49 ∨ v 55 ∨ v 199 ∨ v 235 ∨ v 51 ∨ ¬ v 53 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b56 : v 56 := u5x4 h.g19.c2600 b51 b73 b54 b55
  have b45 : ¬ v 45 := u4x1 h.g8.c704 (neg2 b41) (neg2 b49) (neg2 b53)
  have b48 : ¬ v 48 := u4x1 h.g8.c707 (neg2 b41) (neg2 b49) (neg2 b56)
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b24 : v 24 := u5x0 h.g44.c6253 b127 b48 b199 b235
  exact u4x4 h.g5.c473 (neg2 b21) (neg2 b24) (neg2 b53) (neg2 b56)

theorem d8190 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 216 ∨ ¬ v 244 ∨ v 242 ∨ v 9 ∨ ¬ v 49 ∨ ¬ v 86 ∨ v 57 ∨ ¬ v 43 ∨ v 199 ∨ ¬ v 225 ∨ v 235 ∨ ¬ v 53 ∨ v 66 ∨ ¬ v 74 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b61 : ¬ v 61 := u4x3 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59)
  have b47 : v 47 := u3x2 h.g50.c6932 (neg2 b321) (neg2 b216)
  have b68 : ¬ v 68 := u3x1 h.g32.c4038 (neg2 b243) b9
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  exact u4x4 h.g8.c745 (neg2 b43) (neg2 b47) (neg2 b59) (neg2 b63)

theorem d8191 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 49 ∨ v 55 ∨ v 199 ∨ v 235 ∨ v 51 ∨ ¬ v 53 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b54 : v 54 := u9x1 (d8189 v h) b17 (neg2 b49) b55 b199 b235 b51 (neg2 b53) b127
  have b45 : ¬ v 45 := u4x1 h.g8.c704 (neg2 b41) (neg2 b49) (neg2 b53)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  exact u4x4 h.g5.c471 (neg2 b21) (neg2 b22) (neg2 b53) (neg2 b54)

theorem d8192 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 17 ∨ ¬ v 49 ∨ v 199 ∨ v 235 ∨ ¬ v 53 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c723 (neg2 b45) (neg2 b53) (neg2 b54)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8193 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 49 ∨ ¬ v 86 ∨ v 57 ∨ ¬ v 43 ∨ v 199 ∨ ¬ v 225 ∨ v 235 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 59 ∨ v 330 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b216 : ¬ v 216 := u18x1 (d8190 v h) (neg2 b17) (neg2 b244) b242 b9 (neg2 b49) (neg2 b86) b57 (neg2 b43) b199 (neg2 b225) b235 (neg2 b53) b66 (neg2 b74) (neg2 b59) b127 (neg2 b19)
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b76 : ¬ v 76 := u3x1 h.g32.c4040 (neg2 b243) b21
  have b329 : v 329 := u5x1 h.g51.c7025 (neg2 b67) b330 b331 b332
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b144 : v 144 := u2x1 h.g50.c6993 (neg2 b329)
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  exact u2x2 (d8052 v h) (neg2 b144) b13

theorem d8194 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 49 ∨ v 55 ∨ ¬ v 86 ∨ v 57 ∨ ¬ v 43 ∨ v 199 ∨ ¬ v 225 ∨ v 235 ∨ v 51 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 59 ∨ v 330 ∨ v 274 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : v 17 := u8x0 (d8191 v h) (neg2 b49) b55 b199 b235 b51 (neg2 b53) b127
  have b54 : ¬ v 54 := u7x0 (d8192 v h) (neg2 b17) (neg2 b49) b199 b235 (neg2 b53) b127
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b212 : v 212 := u2x1 h.g50.c6926 (neg2 b321)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b172 : ¬ v 172 := u5x2 h.g40.c5269 b21 b127 b199 b235
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b244 : ¬ v 244 := u16x0 (d8193 v h) (neg2 b1) (neg2 b17) (neg2 b49) (neg2 b86) b57 (neg2 b43) b199 (neg2 b225) b235 (neg2 b53) (neg2 b67) (neg2 b59) b330 b5 (neg2 b19)
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b208 : v 208 := u4x2 h.g39.c5097 b136 b172 b244
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b92 : v 92 := u2x1 h.g29.c3805 (neg2 b207)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b73 : v 73 := u5x1 h.g19.c2599 b51 b54 b55 (neg2 b92)
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  exact u5x5 h.g47.c6627 (neg2 b73) b281 b282 b283 b284

theorem d8195 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 55 ∨ ¬ v 86 ∨ v 57 ∨ ¬ v 43 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b51 : ¬ v 51 := u7x0 (d8177 v h) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b199 : ¬ v 199 := u9x0 (d8180 v h) b196 b380 (neg2 b225) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : v 17 := u8x0 (d8191 v h) (neg2 b49) b55 b199 b235 b51 (neg2 b53) b127
  have b41 : ¬ v 41 := u4x2 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b43)
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b189 : ¬ v 189 := u4x3 (d7745 v h) b41 b322 (neg2 b86)
  have b1 : ¬ v 1 := u17x0 (d8194 v h) (neg2 b49) b55 (neg2 b86) b57 (neg2 b43) b199 (neg2 b225) b235 b51 (neg2 b53) (neg2 b67) (neg2 b59) b330 b274 b5 (neg2 b19)
  have b223 : ¬ v 223 := u3x0 h.g30.c3906 (neg2 b67) b1
  have b116 : v 116 := u4x1 (d7748 v h) b1 b114 (neg2 b67)
  exact u10x10 (d7732 v h) b189 b35 (neg2 b116) b223 b221 b222 (neg2 b17) (neg2 b163) b5 (neg2 b19)

theorem d8196 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 352 ∨ v 380 ∨ ¬ v 225 ∨ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b92 : ¬ v 92 := u4x1 (d8179 v h) b49 b380 (neg2 b225)
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8197 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 55 ∨ ¬ v 49 ∨ v 199 ∨ v 235 ∨ ¬ v 53 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b23 : ¬ v 23 := u4x1 h.g5.c454 (neg2 b17) (neg2 b49) (neg2 b55)
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  exact u4x4 h.g8.c724 (neg2 b45) (neg2 b47) (neg2 b53) (neg2 b55)

theorem d8198 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 49 ∨ v 127 ∨ v 199 ∨ v 235 ∨ ¬ v 53 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u7x0 (d8197 v h) (neg2 b55) (neg2 b49) b199 b235 (neg2 b53) b127
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b45 : ¬ v 45 := u4x1 h.g8.c704 (neg2 b41) (neg2 b49) (neg2 b53)
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  exact u4x4 h.g5.c472 (neg2 b21) (neg2 b23) (neg2 b53) (neg2 b55)

theorem d8199 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 43 ∨ v 199 ∨ v 235 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d8200 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b51 : ¬ v 51 := u7x0 (d8177 v h) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b199 : ¬ v 199 := u9x0 (d8180 v h) b196 b380 (neg2 b225) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8196 v h) b352 b380 (neg2 b225) b90
  have b55 : ¬ v 55 := u6x0 (d8198 v h) (neg2 b49) b127 b199 b235 (neg2 b53)
  have b17 : v 17 := u8x0 (d8191 v h) (neg2 b49) b55 b199 b235 b51 (neg2 b53) b127
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b61 : ¬ v 61 := u4x3 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59)
  have b63 : ¬ v 63 := u7x0 (d8199 v h) (neg2 b43) b199 b235 (neg2 b59) b127 (neg2 b19)
  have b68 : v 68 := u5x4 h.g20.c2797 b57 b61 b66 b63
  have b86 : ¬ v 86 := u11x2 (d8195 v h) (neg2 b49) b55 b57 (neg2 b43) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d8201 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b51 : ¬ v 51 := u7x0 (d8177 v h) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b199 : ¬ v 199 := u9x0 (d8180 v h) b196 b380 (neg2 b225) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5
  have b49 : v 49 := u5x0 (d8196 v h) b352 b380 (neg2 b225) b90
  have b55 : ¬ v 55 := u6x0 (d8198 v h) (neg2 b49) b127 b199 b235 (neg2 b53)
  have b17 : v 17 := u8x0 (d8191 v h) (neg2 b49) b55 b199 b235 b51 (neg2 b53) b127
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b54 : ¬ v 54 := u7x0 (d8192 v h) (neg2 b17) (neg2 b49) b199 b235 (neg2 b53) b127
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b172 : ¬ v 172 := u5x2 h.g40.c5269 b21 b127 b199 b235
  have b43 : ¬ v 43 := u7x0 (d8200 v h) (neg2 b53) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b92 : ¬ v 92 := u3x1 h.g26.c3521 (neg2 b162) b51
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b332 : ¬ v 332 := u3x0 h.g51.c7022 (neg2 b244) b9
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b76 : ¬ v 76 := u3x1 h.g32.c4040 (neg2 b243) b21
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b89 : ¬ v 89 := u5x1 h.g19.c2625 b51 b54 b55 b76
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d8202 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 51 ∨ v 55 ∨ ¬ v 49 ∨ ¬ v 1 ∨ v 53 ∨ ¬ v 67 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b54 : v 54 := u5x2 h.g20.c2652 b51 b53 b55 b76
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d8203 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 253 ∨ ¬ v 17 ∨ v 218 ∨ ¬ v 49 ∨ ¬ v 1 ∨ v 235 ∨ v 199 ∨ ¬ v 74 ∨ ¬ v 67 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c455 (neg2 b17) (neg2 b49) (neg2 b56)
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b184 : ¬ v 184 := u5x2 h.g44.c6244 b24 b127 b199 b235
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  exact u4x4 h.g30.c3888 (neg2 b220) b217 b218 b219

theorem d8204 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 76 ∨ v 211 ∨ v 218 ∨ v 51 ∨ v 55 ∨ ¬ v 49 ∨ ¬ v 1 ∨ v 235 ∨ v 199 ∨ v 53 ∨ ¬ v 74 ∨ ¬ v 67 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b56 : ¬ v 56 := u11x0 (d8203 v h) b253 (neg2 b17) b218 (neg2 b49) (neg2 b1) b235 b199 (neg2 b74) (neg2 b67) b127
  have b54 : v 54 := u5x2 h.g20.c2654 b51 b53 b55 b56
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b22 : ¬ v 22 := u4x1 h.g5.c453 (neg2 b17) (neg2 b49) (neg2 b54)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d8205 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 224 ∨ v 17 ∨ v 211 ∨ v 207 ∨ v 205 ∨ ¬ v 225 ∨ ¬ v 49 ∨ v 68 ∨ ¬ v 88 ∨ ¬ v 1 ∨ v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b222 : ¬ v 222 := u3x0 h.g30.c3900 (neg2 b74) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b15 : v 15 := u4x3 (d7894 v h) (neg2 b67) b11 b5
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b75 : v 75 := u5x3 h.g18.c2268 b43 b73 b46 (neg2 b88)
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b24 : v 24 := u5x0 h.g44.c6253 b127 b48 b199 b235
  have b176 : v 176 := u4x1 h.g41.c5422 b140 b212 b248
  have b299 : ¬ v 299 := u3x0 h.g48.c6749 (neg2 b176) b62
  have b221 : v 221 := u5x1 h.g31.c3921 (neg2 b225) b222 b223 b224
  have b9 : ¬ v 9 := u4x0 h.g0.c53 (neg2 b15) (neg2 b21) (neg2 b24)
  have b93 : v 93 := u2x1 h.g30.c3889 (neg2 b221)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b300 : v 300 := u4x3 h.g48.c6760 (neg2 b93) b298 b299
  exact u2x2 h.g48.c6752 (neg2 b300) b208

theorem d8206 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 55 ∨ ¬ v 49 ∨ v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b92 : ¬ v 92 := u3x1 h.g26.c3521 (neg2 b162) b51
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b76 : v 76 := u8x0 (d8202 v h) b51 b55 (neg2 b49) (neg2 b1) b53 (neg2 b67) b5
  have b17 : ¬ v 17 := u16x0 (d8204 v h) (neg2 b76) b211 b218 b51 b55 (neg2 b49) (neg2 b1) b235 b199 b53 (neg2 b74) (neg2 b67) (neg2 b59) b127 (neg2 b19)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b54 : ¬ v 54 := u18x0 (d8205 v h) b224 b17 b211 b207 b205 (neg2 b225) (neg2 b49) b68 (neg2 b88) (neg2 b1) b43 b235 b199 (neg2 b67) (neg2 b59) b5 (neg2 b19)
  have b56 : v 56 := u5x4 h.g20.c2654 b51 b53 b54 b55
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b366 : ¬ v 366 := u2x0 h.g54.c7299 b184
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  exact u5x5 h.g54.c7323 (neg2 b76) b365 b366 b367 b368

theorem d8207 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 215 ∨ v 90 ∨ ¬ v 41 ∨ v 73 ∨ ¬ v 88 ∨ ¬ v 1 ∨ v 43 ∨ ¬ v 67 ∨ v 330 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b11 : v 11 := u4x1 (d7894 v h) (neg2 b67) b5 b15
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b47 : v 47 := u5x3 h.g18.c2274 b43 b73 b46 (neg2 b88)
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b332 : ¬ v 332 := u3x0 h.g51.c7024 (neg2 b256) b15
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d8208 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 41 ∨ ¬ v 51 ∨ ¬ v 49 ∨ v 199 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  exact u5x5 h.g35.c4467 b18 b127 b42 b199 b58

theorem d8209 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 51 ∨ ¬ v 49 ∨ v 235 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c707 (neg2 b41) (neg2 b49) (neg2 b56)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d8210 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 49 ∨ v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b51 : v 51 := u11x0 (d8206 v h) b55 (neg2 b49) b43 b235 b199 (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b50 : ¬ v 50 := u8x0 (d8208 v h) (neg2 b41) (neg2 b51) (neg2 b49) b199 (neg2 b59) b127 (neg2 b19)
  have b56 : ¬ v 56 := u7x0 (d8209 v h) (neg2 b51) (neg2 b49) b235 b199 b127 (neg2 b19)
  have b54 : v 54 := u5x2 h.g19.c2573 b50 b53 b55 b56
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b46 : ¬ v 46 := u7x1 (d7818 v h) (neg2 b49) b235 (neg2 b54) (neg2 b51) b199 (neg2 b19)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8211 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 49 ∨ v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b55 : v 55 := u10x0 (d8210 v h) (neg2 b49) b43 b235 b199 (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b23 : v 23 := u5x0 h.g43.c5928 b127 b47 b199 b235
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b51 : ¬ v 51 := u4x2 h.g5.c465 (neg2 b19) (neg2 b23) (neg2 b55)
  have b17 : ¬ v 17 := u4x0 h.g5.c454 (neg2 b23) (neg2 b49) (neg2 b55)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b92 : ¬ v 92 := u3x1 h.g26.c3521 (neg2 b162) b51
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b15 : v 15 := u11x0 (d8207 v h) b215 b90 (neg2 b41) b73 (neg2 b88) (neg2 b1) b43 (neg2 b67) b330 b5
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b46 : v 46 := u5x2 h.g18.c2274 b43 b73 b47 (neg2 b88)
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b11 : ¬ v 11 := u4x1 h.g1.c117 (neg2 b1) (neg2 b41) (neg2 b46)
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b75 : v 75 := u5x3 h.g20.c2648 b51 b53 b54 b56
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b252 : v 252 := u2x1 h.g51.c7017 (neg2 b332)
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b250 : v 250 := u4x2 h.g33.c4095 (neg2 b252) b249 b251
  have b327 : ¬ v 327 := u3x0 h.g50.c6982 (neg2 b180) b63
  have b94 : v 94 := u2x1 h.g32.c4079 (neg2 b250)
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d8212 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b55 : v 55 := u10x0 (d8210 v h) (neg2 b49) b43 b235 b199 (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b41 : ¬ v 41 := u10x0 (d8211 v h) (neg2 b49) b43 b235 b199 (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b51 : ¬ v 51 := u4x3 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c454 (neg2 b17) (neg2 b49) (neg2 b55)
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b92 : ¬ v 92 := u3x1 h.g26.c3521 (neg2 b162) b51
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b180 : ¬ v 180 := u5x2 h.g43.c5919 b23 b127 b199 b235
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b251 : v 251 := u4x3 h.g33.c4095 (neg2 b252) b249 b250
  have b189 : ¬ v 189 := u3x1 h.g55.c7391 (neg2 b377) b41
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b152 : ¬ v 152 := u3x0 h.g25.c3456 (neg2 b96) b57
  have b153 : ¬ v 153 := u5x0 h.g25.c3457 b149 b150 b151 b152
  have b39 : v 39 := u5x1 h.g42.c5803 b13 b153 b189 (neg2 b252)
  have b33 : ¬ v 33 := u4x0 h.g7.c650 (neg2 b39) (neg2 b49) (neg2 b55)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d8213 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ ¬ v 162 ∨ ¬ v 1 ∨ v 235 ∨ v 199 ∨ ¬ v 106 ∨ ¬ v 67 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b2 : v 2 := u4x2 (d7847 v h) b70 (neg2 b67) b72
  have b7 : v 7 := u4x2 (d7901 v h) b80 b78 (neg2 b67)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d8214 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 41 ∨ ¬ v 1 ∨ v 235 ∨ v 199 ∨ ¬ v 74 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : ¬ v 2 := u4x1 h.g1.c113 (neg2 b1) (neg2 b41) (neg2 b42)
  exact u2x2 (d7932 v h) (neg2 b101) b2

theorem d8215 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 41 ∨ v 155 ∨ ¬ v 1 ∨ v 235 ∨ v 199 ∨ ¬ v 106 ∨ ¬ v 67 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u7x0 (d8214 v h) (neg2 b41) (neg2 b1) b235 b199 (neg2 b74) b127
  have b2 : ¬ v 2 := u4x1 h.g0.c29 (neg2 b1) (neg2 b17) (neg2 b18)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b11 : v 11 := u5x2 h.g9.c807 b2 b69 (neg2 b67) b72
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8216 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 153 ∨ ¬ v 41 ∨ v 68 ∨ ¬ v 88 ∨ ¬ v 1 ∨ v 43 ∨ v 235 ∨ v 199 ∨ v 53 ∨ ¬ v 106 ∨ ¬ v 67 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b17 : ¬ v 17 := u10x0 (d8215 v h) (neg2 b41) b155 (neg2 b1) b235 b199 (neg2 b106) (neg2 b67) b127 (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u7x0 (d8214 v h) (neg2 b41) (neg2 b1) b235 b199 (neg2 b74) b127
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b75 : v 75 := u5x3 h.g18.c2268 b43 b73 b46 (neg2 b88)
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b21 : v 21 := u5x1 h.g12.c1340 b17 (neg2 b74) (neg2 b75) b68
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b9 : ¬ v 9 := u4x0 h.g0.c51 (neg2 b11) (neg2 b21) (neg2 b22)
  have b34 : v 34 := u5x1 h.g34.c4425 b2 b153 (neg2 b194) b58
  have b37 : v 37 := u5x1 h.g40.c5160 b9 b153 b53 b61
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d8218 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 1 ∨ v 235 ∨ v 199 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d8219 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b49 : ¬ v 49 := u9x0 (d8212 v h) b43 b235 b199 (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b41 : v 41 := u11x0 (d8213 v h) b49 (neg2 b162) (neg2 b1) b235 b199 (neg2 b106) (neg2 b67) (neg2 b59) b127 (neg2 b19)
  have b18 : v 18 := u7x0 (d8214 v h) (neg2 b41) (neg2 b1) b235 b199 (neg2 b74) b127
  have b17 : ¬ v 17 := u10x0 (d8215 v h) (neg2 b41) b155 (neg2 b1) b235 b199 (neg2 b106) (neg2 b67) b127 (neg2 b19)
  have b153 : ¬ v 153 := u5x2 h.g33.c4218 b17 b127 b49 b235
  have b2 : v 2 := u15x0 (d8216 v h) b153 (neg2 b41) b68 (neg2 b88) (neg2 b1) b43 b235 b199 b53 (neg2 b106) (neg2 b67) (neg2 b59) b127 (neg2 b19)
  have b15 : ¬ v 15 := u8x0 (d8218 v h) (neg2 b2) (neg2 b18) (neg2 b41) (neg2 b1) b235 b199 b127
  have b11 : v 11 := u4x1 (d7894 v h) (neg2 b67) b5 b15
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8220 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d8221 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 43 ∨ v 235 ∨ v 199 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : ¬ v 48 := u4x1 h.g8.c746 (neg2 b43) (neg2 b59) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d8222 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 199 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b43 : v 43 := u8x0 (d8219 v h) b235 b199 (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u7x0 (d8199 v h) (neg2 b43) b199 b235 (neg2 b59) b127 (neg2 b19)
  have b61 : ¬ v 61 := u7x0 (d8220 v h) (neg2 b43) b235 b199 (neg2 b59) b127 (neg2 b19)
  have b64 : ¬ v 64 := u7x0 (d8221 v h) (neg2 b43) b235 b199 (neg2 b59) b127 (neg2 b19)
  have b57 : v 57 := u5x0 h.g20.c2799 b61 b66 b63 b64
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b41 : ¬ v 41 := u4x0 h.g8.c730 (neg2 b43) (neg2 b57) (neg2 b59)
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d8223 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 63 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : ¬ v 47 := u4x1 h.g8.c717 (neg2 b43) (neg2 b51) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  exact u5x5 h.g43.c5930 b23 b127 b47 b199 b63

theorem d8224 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c718 (neg2 b43) (neg2 b51) (neg2 b56)
  have b64 : v 64 := u5x4 h.g44.c6255 b24 b127 b48 b199
  exact u4x4 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59) (neg2 b64)

theorem d8225 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  exact u7x7 (d8223 v h) (neg2 b55) b63 (neg2 b43) (neg2 b51) b199 b127 (neg2 b19)

theorem d8226 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 51 ∨ v 199 ∨ v 53 ∨ v 66 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u7x0 (d8224 v h) (neg2 b43) (neg2 b51) b199 (neg2 b59) b127 (neg2 b19)
  have b55 : ¬ v 55 := u7x0 (d8225 v h) (neg2 b43) (neg2 b51) b199 (neg2 b59) b127 (neg2 b19)
  have b49 : v 49 := u5x0 h.g19.c2474 b53 b66 b55 b56
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  exact u5x5 h.g33.c4223 b17 b127 b41 b199 b57

theorem d8227 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 51 ∨ v 199 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c707 (neg2 b41) (neg2 b49) (neg2 b56)
  exact u5x5 h.g44.c6255 b24 b127 b48 b199 b64

theorem d8228 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 94 ∨ ¬ v 51 ∨ ¬ v 189 ∨ v 199 ∨ v 53 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b41 : v 41 := u5x2 h.g33.c4226 b17 b127 (neg2 b189) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b50 : ¬ v 50 := u8x0 (d8208 v h) (neg2 b41) (neg2 b51) (neg2 b49) b199 (neg2 b59) b127 (neg2 b19)
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b54 : ¬ v 54 := u4x3 h.g5.c464 (neg2 b19) (neg2 b22) (neg2 b51)
  have b56 : ¬ v 56 := u8x0 (d8227 v h) (neg2 b41) (neg2 b49) (neg2 b51) b199 (neg2 b59) b127 (neg2 b19)
  have b55 : v 55 := u5x3 h.g19.c2573 b50 b53 b54 b56
  have b47 : ¬ v 47 := u4x1 h.g8.c706 (neg2 b41) (neg2 b49) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  exact u5x5 h.g43.c5930 b23 b127 b47 b199 b63

theorem d8229 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 355 ∨ v 187 ∨ v 23 ∨ v 63 ∨ v 185 ∨ ¬ v 94 ∨ v 84 ∨ v 68 ∨ ¬ v 1 ∨ ¬ v 51 ∨ ¬ v 189 ∨ v 82 ∨ v 66 ∨ ¬ v 74 ∨ ¬ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 35 ∨ v 265 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b186 : ¬ v 186 := u3x0 h.g28.c3672 (neg2 b94) b57
  have b61 : v 61 := u5x1 h.g20.c2806 b57 (neg2 b94) b63 b68
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b96 : ¬ v 96 := u3x1 h.g28.c3688 (neg2 b188) b57
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b17 : v 17 := u5x0 h.g12.c1334 b21 b66 b23 b68
  exact u17x17 (d8167 v h) b96 (neg2 b189) b84 (neg2 b1) b250 b23 b95 b57 (neg2 b17) b241 (neg2 b51) b82 (neg2 b67) (neg2 b163) b35 b265 (neg2 b19)

theorem d8230 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3972 (neg2 b67) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b235 : v 235 := u7x0 (d8222 v h) b199 (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b51 : v 51 := u5x3 h.g36.c4680 b5 b35 (neg2 b163) (neg2 b235)
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b43 : ¬ v 43 := u8x0 (d8226 v h) (neg2 b51) b199 b53 b66 (neg2 b59) b127 (neg2 b19)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b232 : v 232 := u5x2 h.g31.c3987 (neg2 b235) b231 b233 b234
  have b94 : v 94 := u2x1 h.g31.c3963 (neg2 b232)
  have b49 : ¬ v 49 := u9x0 (d8228 v h) (neg2 b94) (neg2 b51) (neg2 b189) b199 b53 (neg2 b59) b127 (neg2 b19)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b55 : v 55 := u5x3 h.g19.c2472 b49 b53 b66 b68
  have b91 : ¬ v 91 := u5x3 h.g19.c2469 b49 b53 b66 b68
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b47 : v 47 := u5x2 h.g43.c5930 b23 b127 b199 b63
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b57 : v 57 := u21x0 (d8229 v h) b355 b187 b23 b63 b185 (neg2 b94) b84 b68 (neg2 b1) (neg2 b51) (neg2 b189) b82 b66 (neg2 b74) (neg2 b67) (neg2 b59) (neg2 b163) b35 b265 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b186 : ¬ v 186 := u3x0 h.g28.c3668 (neg2 b74) b17
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b41 : v 41 := u3x2 h.g28.c3687 (neg2 b188) (neg2 b88)
  have b76 : ¬ v 76 := u3x1 h.g28.c3684 (neg2 b188) b17
  have b39 : ¬ v 39 := u4x1 h.g7.c622 (neg2 b33) (neg2 b41) (neg2 b47)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  exact u4x4 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33) (neg2 b38)

theorem d8231 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 51 ∨ ¬ v 55 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b199 : v 199 := u6x0 (d8230 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b43 : ¬ v 43 := u6x2 (d8175 v h) (neg2 b57) b235 (neg2 b51) (neg2 b59) (neg2 b19)
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b21 : v 21 := u5x1 h.g12.c1334 b17 b66 b23 b68
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b6 : v 6 := u8x0 (d8173 v h) (neg2 b162) (neg2 b1) (neg2 b57) b63 b61 (neg2 b106) (neg2 b163)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  exact u5x5 h.g10.c1090 b3 b10 b66 b14 b68

theorem d8232 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 17 ∨ v 57 ∨ v 23 ∨ v 63 ∨ v 66 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x1 h.g12.c1334 b17 b66 b23 b68
  have b61 : v 61 := u5x1 h.g20.c2797 b57 b66 b63 b68
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d8233 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 57 ∨ v 63 ∨ ¬ v 51 ∨ v 235 ∨ v 53 ∨ v 66 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : ¬ v 64 := u7x0 (d8176 v h) b235 (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b61 : v 61 := u5x1 h.g20.c2799 b57 b66 b63 b64
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d8234 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 55 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u6x0 (d8230 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b63 : ¬ v 63 := u4x3 h.g9.c773 (neg2 b51) (neg2 b55) (neg2 b59)
  have b23 : ¬ v 23 := u4x1 h.g5.c465 (neg2 b19) (neg2 b51) (neg2 b55)
  have b57 : ¬ v 57 := u8x0 (d8231 v h) (neg2 b51) (neg2 b55) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u10x0 (d8233 v h) b57 b63 (neg2 b51) b235 b53 b66 (neg2 b59) b127 (neg2 b19)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b61 : v 61 := u5x1 h.g20.c2797 b57 b66 b63 b68
  have b17 : v 17 := u8x1 (d8232 v h) b68 b57 b23 b63 b66 (neg2 b59) (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b6 : v 6 := u9x1 (d8170 v h) b43 b23 (neg2 b17) b21 (neg2 b67) (neg2 b163) b35 b5
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b14 : ¬ v 14 := u4x1 h.g3.c325 (neg2 b6) (neg2 b51) (neg2 b55)
  exact u5x5 h.g10.c1090 b3 b10 b66 b14 b68

theorem d8235 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u6x0 (d8230 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b51 : ¬ v 51 := u7x0 (d8234 v h) (neg2 b55) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b49 : v 49 := u5x0 (d8196 v h) b352 b380 (neg2 b225) b90
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b135 : ¬ v 135 := u3x0 h.g24.c3347 (neg2 b92) b53
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b13 : ¬ v 13 := u4x1 h.g1.c146 (neg2 b1) (neg2 b49) (neg2 b55)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b252 : v 252 := u2x1 h.g51.c7017 (neg2 b332)
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b256 : v 256 := u2x1 h.g55.c7423 (neg2 b381)
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  have b15 : v 15 := u3x2 h.g51.c7024 (neg2 b332) (neg2 b256)
  have b33 : v 33 := u3x2 h.g52.c7142 (neg2 b347) (neg2 b225)
  have b40 : v 40 := u3x2 h.g52.c7148 (neg2 b347) (neg2 b256)
  exact u4x4 h.g1.c91 (neg2 b1) (neg2 b15) (neg2 b33) (neg2 b40)

theorem d8236 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 92 ∨ v 380 ∨ v 55 ∨ v 346 ∨ v 53 ∨ v 133 ∨ v 345 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b135 : ¬ v 135 := u3x0 h.g24.c3347 (neg2 b92) b53
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b252 : ¬ v 252 := u3x1 h.g55.c7430 (neg2 b381) b55
  have b347 : v 347 := u4x3 h.g52.c7149 (neg2 b83) b345 b346
  exact u2x2 h.g52.c7141 (neg2 b347) b252

theorem d8237 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u6x0 (d8235 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b199 : v 199 := u6x0 (d8230 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b133 : ¬ v 133 := u2x0 h.g24.c3325 b82
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b49 : v 49 := u5x0 (d8196 v h) b352 b380 (neg2 b225) b90
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b84 : ¬ v 84 := u3x1 h.g29.c3752 (neg2 b198) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3521 (neg2 b92) b51
  have b54 : v 54 := u5x2 h.g20.c2653 b51 b53 b55 (neg2 b92)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b1 : v 1 := u4x0 (d7748 v h) b116 b114 (neg2 b67)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b76 : v 76 := u8x0 (d8202 v h) b51 b55 (neg2 b49) (neg2 b1) b53 (neg2 b67) b5
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b136 : ¬ v 136 := u8x0 (d8236 v h) (neg2 b92) b380 b55 b346 b53 b133 b345
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b211 : v 211 := u5x1 (d8186 v h) b11 (neg2 b276) (neg2 b86) (neg2 b67)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b22 : v 22 := u3x2 h.g30.c3833 (neg2 b211) (neg2 b76)
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b212 : v 212 := u2x1 h.g50.c6926 (neg2 b321)
  have b38 : v 38 := u5x1 h.g41.c5500 b11 b46 (neg2 b212) b62
  have b33 : ¬ v 33 := u4x0 h.g7.c649 (neg2 b38) (neg2 b49) (neg2 b54)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  exact u4x4 h.g52.c7149 (neg2 b83) b345 b346 b347

theorem d8239 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 33 ∨ ¬ v 1 ∨ ¬ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b252 : v 252 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b291 : v 291 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : v 13 := u3x2 h.g46.c6559 (neg2 b276) (neg2 b252)
  have b39 : v 39 := u3x2 h.g47.c6683 (neg2 b291) (neg2 b252)
  exact u4x4 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33) (neg2 b39)

theorem d8242 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 1 ∨ ¬ v 49 ∨ ¬ v 51 ∨ ¬ v 74 ∨ v 112 ∨ ¬ v 67 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u4x1 h.g1.c143 (neg2 b1) (neg2 b49) (neg2 b52)
  have b20 : ¬ v 20 := u4x1 h.g5.c462 (neg2 b19) (neg2 b51) (neg2 b52)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b111 : ¬ v 111 := u3x0 h.g22.c3177 (neg2 b67) b7
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d8244 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 51 ∨ v 55 ∨ v 235 ∨ v 53 ∨ v 66 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u6x0 (d8175 v h) b235 (neg2 b43) (neg2 b51) (neg2 b59) (neg2 b19)
  have b63 : v 63 := u10x2 (d8233 v h) (neg2 b43) b57 (neg2 b51) b235 b53 b66 (neg2 b59) b127 (neg2 b19)
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b47 : ¬ v 47 := u4x1 h.g8.c745 (neg2 b43) (neg2 b59) (neg2 b63)
  exact u5x5 h.g43.c5934 b23 b127 b47 b55 b235

theorem d8245 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b53 : ¬ v 53 := u6x0 (d8201 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b199 : v 199 := u6x0 (d8230 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b55 : ¬ v 55 := u6x0 (d8235 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : v 51 := u6x0 (d8237 v h) (neg2 b67) (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u9x0 (d8244 v h) (neg2 b51) b55 b235 b53 b66 (neg2 b59) b127 (neg2 b19)
  have b1 : v 1 := u6x1 (d8126 v h) (neg2 b67) b43 (neg2 b163) b35 b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b49 : v 49 := u5x0 h.g19.c2472 b53 b66 b55 b68
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b52 : ¬ v 52 := u8x0 (d8242 v h) (neg2 b1) (neg2 b49) (neg2 b51) (neg2 b74) b112 (neg2 b67) (neg2 b19)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b56 : v 56 := u5x4 h.g20.c2726 b52 b53 (neg2 b90) b55
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b376 : ¬ v 376 := u2x0 h.g55.c7382 b148
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b378 : v 378 := u4x3 h.g55.c7406 (neg2 b88) b376 b377
  exact u2x2 h.g55.c7398 (neg2 b378) b256

theorem d8246 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 17 ∨ v 57 ∨ ¬ v 74 ∨ v 66 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d8247 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 17 ∨ v 57 ∨ ¬ v 74 ∨ v 66 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b21 : v 21 := u5x1 h.g12.c1339 b17 (neg2 b74) b67 b24
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d8248 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 1 ∨ v 57 ∨ ¬ v 106 ∨ v 43 ∨ ¬ v 199 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b68 : v 68 := u8x0 (d8246 v h) b17 b57 (neg2 b74) b66 b67 (neg2 b59) (neg2 b19)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b102 : ¬ v 102 := u5x0 (d7766 v h) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b56 : ¬ v 56 := u9x0 (d8247 v h) b17 b57 (neg2 b74) b66 (neg2 b51) b67 (neg2 b59) (neg2 b19)
  exact u5x5 h.g19.c2564 b50 b53 (neg2 b90) b55 b56

theorem d8249 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 57 ∨ ¬ v 106 ∨ v 43 ∨ ¬ v 199 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b49 : ¬ v 49 := u15x0 (d8248 v h) (neg2 b1) b57 (neg2 b106) b43 (neg2 b199) b66 b53 (neg2 b51) b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b92 : ¬ v 92 := u5x4 h.g19.c2467 b49 b53 b66 b67
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b17 : v 17 := u9x1 (d8247 v h) (neg2 b56) b57 (neg2 b74) b66 (neg2 b51) b67 (neg2 b59) (neg2 b19)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b102 : ¬ v 102 := u5x0 (d7766 v h) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b71 : v 71 := u5x3 h.g12.c1420 b18 b21 (neg2 b74) b24
  exact u3x3 h.g26.c3509 (neg2 b161) (neg2 b71) b6

theorem d8250 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ ¬ v 225 ∨ v 275 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d8251 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 1 ∨ v 43 ∨ ¬ v 199 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b57 : v 57 := u14x1 (d8249 v h) (neg2 b1) (neg2 b106) b43 (neg2 b199) b66 b53 (neg2 b51) b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b92 : ¬ v 92 := u5x4 h.g19.c2467 b49 b53 b66 b67
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b21 : v 21 := u5x1 h.g12.c1339 b17 (neg2 b74) b67 b24
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b102 : ¬ v 102 := u5x0 (d7766 v h) (neg2 b74) (neg2 b90) (neg2 b51) (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  exact u5x5 h.g20.c2874 b58 b61 b70 b71 b64

theorem d8252 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 70 ∨ v 43 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b6 : v 6 := u6x1 (d8155 v h) (neg2 b70) b162 b43 (neg2 b163) b5
  have b21 : v 21 := u5x1 h.g12.c1330 b17 b66 b67 b24
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b16 : ¬ v 16 := u4x1 h.g3.c326 (neg2 b6) (neg2 b51) (neg2 b56)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b19) (neg2 b21)
  exact u5x5 h.g10.c1086 b3 b10 b66 b67 b16

theorem d8253 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 70 ∨ ¬ v 75 ∨ v 43 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : ¬ v 57 := u12x0 (d8252 v h) (neg2 b70) b43 b66 b53 (neg2 b51) b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b6 : v 6 := u6x1 (d8155 v h) (neg2 b70) b162 b43 (neg2 b163) b5
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b16 : ¬ v 16 := u4x1 h.g3.c326 (neg2 b6) (neg2 b51) (neg2 b56)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b3 : v 3 := u5x0 h.g10.c1086 b10 b66 b67 b16
  have b17 : v 17 := u5x0 h.g12.c1333 b21 b66 (neg2 b75) b24
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17) (neg2 b19)

theorem d8254 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 17 ∨ v 57 ∨ v 66 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b21 : v 21 := u5x1 h.g12.c1330 b17 b66 b67 b24
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d8255 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 223 ∨ ¬ v 49 ∨ v 57 ∨ ¬ v 70 ∨ v 43 ∨ ¬ v 225 ∨ v 66 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b6 : v 6 := u6x1 (d8155 v h) (neg2 b70) b162 b43 (neg2 b163) b5
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  exact u3x3 h.g30.c3899 (neg2 b222) (neg2 b70) b3

theorem d8256 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b43 : ¬ v 43 := u9x0 (d8244 v h) (neg2 b51) b55 b235 b53 b66 (neg2 b59) b127 (neg2 b19)
  have b1 : v 1 := u4x0 (d8250 v h) (neg2 b225) b275 b274
  have b106 : ¬ v 106 := u13x0 (d8251 v h) (neg2 b1) b43 (neg2 b199) b66 b53 (neg2 b51) b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b57 : ¬ v 57 := u12x0 (d8252 v h) (neg2 b70) b43 b66 b53 (neg2 b51) b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b49 : v 49 := u13x0 (d8253 v h) (neg2 b70) (neg2 b75) b43 b66 b53 (neg2 b51) b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b61 : v 61 := u12x0 (d8255 v h) b223 (neg2 b49) b57 (neg2 b70) b43 (neg2 b225) b66 (neg2 b51) b67 (neg2 b163) b5
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b6 : v 6 := u6x1 (d8155 v h) (neg2 b70) b162 b43 (neg2 b163) b5
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  exact u5x5 h.g10.c1086 b3 b10 b66 b67 b16

theorem d8257 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 57 ∨ v 199 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ v 67 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b56 : ¬ v 56 := u8x0 (d8254 v h) b17 b57 b66 (neg2 b51) b67 (neg2 b59) (neg2 b19)
  have b50 : ¬ v 50 := u8x0 (d8208 v h) (neg2 b41) (neg2 b51) (neg2 b49) b199 (neg2 b59) b127 (neg2 b19)
  have b54 : v 54 := u5x2 h.g19.c2573 b50 b53 b55 b56
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  exact u5x5 h.g42.c5605 b22 b127 b46 b199 b62

theorem d8258 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 56 ∨ v 199 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b46 : ¬ v 46 := u4x0 h.g8.c727 (neg2 b48) (neg2 b54) (neg2 b56)
  exact u5x5 h.g42.c5605 b22 b127 b46 b199 b62

theorem d8260 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 327 ∨ v 383 ∨ ¬ v 17 ∨ v 57 ∨ ¬ v 266 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b355 : v 355 := u5x2 (d7784 v h) b57 b383 (neg2 b189) b327
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b180 : v 180 := u2x1 h.g53.c7208 (neg2 b355)
  have b153 : ¬ v 153 := u3x1 h.g53.c7209 (neg2 b355) b57
  have b23 : v 23 := u3x2 h.g45.c6477 (neg2 b266) (neg2 b180)
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b13 : ¬ v 13 := u4x1 h.g0.c34 (neg2 b1) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  exact u5x5 h.g43.c5810 b13 b39 b153 b55 b63

theorem d8261 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 327 ∨ v 324 ∨ v 22 ∨ ¬ v 72 ∨ v 50 ∨ v 383 ∨ ¬ v 17 ∨ v 188 ∨ v 185 ∨ ¬ v 68 ∨ v 323 ∨ v 57 ∨ v 53 ∨ v 274 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b185 : ¬ v 185 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b187 : ¬ v 187 := u3x0 h.g28.c3680 (neg2 b95) b57
  have b186 : v 186 := u5x2 h.g28.c3689 (neg2 b189) b185 b187 b188
  have b90 : v 90 := u2x1 h.g28.c3665 (neg2 b186)
  have b102 : ¬ v 102 := u3x0 h.g22.c3108 (neg2 b90) b50
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b248 : v 248 := u2x1 h.g50.c6959 (neg2 b325)
  have b244 : ¬ v 244 := u3x1 h.g50.c6964 (neg2 b325) b53
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b75 : ¬ v 75 := u3x1 h.g32.c4057 (neg2 b246) b22
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  exact u4x4 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3) (neg2 b12)

theorem d8262 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 72 ∨ v 50 ∨ v 383 ∨ v 380 ∨ ¬ v 17 ∨ v 188 ∨ ¬ v 68 ∨ v 49 ∨ v 57 ∨ v 43 ∨ v 199 ∨ v 53 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b235 : ¬ v 235 := u11x0 (d8260 v h) b327 b383 (neg2 b17) b57 (neg2 b266) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b189 : ¬ v 189 := u17x0 (d8261 v h) b327 b324 b22 (neg2 b72) b50 b383 (neg2 b17) b188 b185 (neg2 b68) b323 b57 b53 b274 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b352 : v 352 := u5x1 (d8196 v h) b49 b380 (neg2 b225) b90
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b158 : ¬ v 158 := u3x1 h.g53.c7185 (neg2 b352) b50
  have b23 : v 23 := u5x0 h.g43.c5919 b127 (neg2 b180) b199 b235
  have b3 : v 3 := u4x1 (d7974 v h) b158 b49 b57
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b70 : ¬ v 70 := u6x0 (d8155 v h) b6 b162 b43 (neg2 b163) b5
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b177 : ¬ v 177 := u3x0 h.g27.c3609 (neg2 b69) b14
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : v 178 := u4x2 h.g27.c3631 (neg2 b180) b177 b179
  exact u2x2 h.g27.c3615 (neg2 b178) b86

theorem d8263 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 235 ∨ ¬ v 22 ∨ v 50 ∨ v 54 ∨ ¬ v 17 ∨ v 49 ∨ v 57 ∨ v 199 ∨ v 55 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b352 : v 352 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b158 : ¬ v 158 := u3x1 h.g53.c7185 (neg2 b352) b50
  have b23 : v 23 := u5x0 h.g43.c5919 b127 (neg2 b180) b199 b235
  have b3 : v 3 := u4x1 (d7974 v h) b158 b49 b57
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b39 : v 39 := u5x1 h.g43.c5900 b14 (neg2 b180) b55 b63
  have b38 : v 38 := u5x1 h.g42.c5566 b12 b158 b54 b62
  exact u4x4 h.g5.c418 (neg2 b22) (neg2 b23) (neg2 b38) (neg2 b39)

theorem d8264 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 22 ∨ ¬ v 72 ∨ v 50 ∨ v 54 ∨ v 380 ∨ v 21 ∨ ¬ v 17 ∨ v 24 ∨ v 162 ∨ v 207 ∨ v 49 ∨ v 57 ∨ v 43 ∨ v 199 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4683 b5 b35 b43 b189
  have b225 : v 225 := u5x4 h.g36.c4673 b5 b35 (neg2 b163) b189
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b352 : ¬ v 352 := u13x0 (d8263 v h) b235 (neg2 b22) b50 b54 (neg2 b17) b49 b57 b199 b55 (neg2 b59) b127 (neg2 b19)
  have b90 : v 90 := u5x4 (d8196 v h) b49 b352 b380 (neg2 b225)
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b102 : ¬ v 102 := u3x0 h.g22.c3108 (neg2 b90) b50
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b158 : ¬ v 158 := u3x1 h.g50.c6953 (neg2 b324) b50
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u4x1 (d7974 v h) b158 b49 b57
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b70 : ¬ v 70 := u6x0 (d8155 v h) b6 b162 b43 (neg2 b163) b5
  have b71 : ¬ v 71 := u5x3 h.g11.c1160 b6 (neg2 b69) b12 (neg2 b72)
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b18 : v 18 := u5x0 h.g12.c1411 b21 b70 b71 b24
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d8265 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 243 ∨ ¬ v 189 ∨ ¬ v 22 ∨ ¬ v 72 ∨ v 50 ∨ v 21 ∨ ¬ v 17 ∨ v 24 ∨ v 162 ∨ v 43 ∨ v 53 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b241 : ¬ v 241 := u3x0 h.g32.c4028 (neg2 b90) b53
  have b102 : ¬ v 102 := u3x0 h.g22.c3108 (neg2 b90) b50
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b70 : ¬ v 70 := u6x0 (d8155 v h) b6 b162 b43 (neg2 b163) b5
  have b71 : ¬ v 71 := u5x3 h.g11.c1160 b6 (neg2 b69) b12 (neg2 b72)
  have b75 : v 75 := u5x3 h.g11.c1157 b6 (neg2 b69) b12 (neg2 b72)
  have b18 : v 18 := u5x0 h.g12.c1411 b21 b70 b71 b24
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b276 : v 276 := u4x1 (d7787 v h) b1 (neg2 b189) b274
  exact u2x2 h.g46.c6553 (neg2 b276) b244

theorem d8266 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 54 ∨ v 383 ∨ v 380 ∨ v 21 ∨ ¬ v 17 ∨ v 24 ∨ ¬ v 68 ∨ v 92 ∨ v 49 ∨ v 57 ∨ v 43 ∨ v 199 ∨ v 53 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b92 : ¬ v 92 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b72 : v 72 := u5x4 h.g19.c2571 b50 b53 b54 b55
  have b22 : v 22 := u18x0 (d8262 v h) (neg2 b72) b50 b383 b380 (neg2 b17) b188 (neg2 b68) b49 b57 b43 b199 b53 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b189 : v 189 := u20x0 (d8264 v h) (neg2 b22) (neg2 b72) b50 b54 b380 b21 (neg2 b17) b24 b162 b207 b49 b57 b43 b199 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b90 : ¬ v 90 := u15x0 (d8265 v h) b243 (neg2 b189) (neg2 b22) (neg2 b72) b50 b21 (neg2 b17) b24 b162 b43 b53 (neg2 b163) b5 (neg2 b19)
  have b186 : ¬ v 186 := u2x0 h.g28.c3665 b90
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b174 : ¬ v 174 := u3x0 h.g27.c3596 (neg2 b91) b54
  have b95 : ¬ v 95 := u3x1 h.g28.c3680 (neg2 b187) b57
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b327 : v 327 := u4x2 h.g50.c6992 (neg2 b94) b326 b328
  have b176 : v 176 := u2x1 h.g50.c6976 (neg2 b327)
  have b352 : ¬ v 352 := u3x0 h.g53.c7189 (neg2 b176) b54
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  have b244 : ¬ v 244 := u3x1 h.g53.c7196 (neg2 b353) b53
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b175 : ¬ v 175 := u3x0 h.g27.c3599 (neg2 b68) b11
  exact u4x4 h.g27.c3606 (neg2 b176) b173 b174 b175

theorem d8267 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b199 : ¬ v 199 := u9x0 (d8256 v h) b66 b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u8x0 (d8226 v h) (neg2 b51) b199 b53 b66 (neg2 b59) b127 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u11x0 (d8257 v h) b57 b199 b66 b53 (neg2 b51) b55 b67 (neg2 b59) b127 (neg2 b19)
  have b92 : ¬ v 92 := u5x4 h.g19.c2467 b49 b53 b66 b67
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b17 : v 17 := u8x1 (d8254 v h) (neg2 b56) b57 b66 (neg2 b51) b67 (neg2 b59) (neg2 b19)
  have b61 : v 61 := u5x1 h.g20.c2793 b57 b66 b67 b64
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b184 : ¬ v 184 := u5x2 h.g44.c6246 b24 b127 b199 b64
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b54 : ¬ v 54 := u7x0 (d8258 v h) (neg2 b56) b199 (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b50 : v 50 := u19x0 (d8266 v h) b54 b383 b380 b21 (neg2 b17) b24 (neg2 b68) b92 b49 b57 b43 b199 b53 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b18 : ¬ v 18 := u4x0 h.g5.c456 (neg2 b19) (neg2 b50) (neg2 b51)
  have b42 : ¬ v 42 := u4x0 h.g8.c713 (neg2 b48) (neg2 b50) (neg2 b56)
  exact u5x5 h.g35.c4467 b18 b127 b42 b199 b58

theorem d8268 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b199 : ¬ v 199 := u9x0 (d8256 v h) b66 b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u8x0 (d8226 v h) (neg2 b51) b199 b53 b66 (neg2 b59) b127 (neg2 b19)
  have b57 : v 57 := u9x0 (d8267 v h) b66 b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b70 : ¬ v 70 := u12x1 (d8252 v h) (neg2 b57) b43 b66 b53 (neg2 b51) b55 b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b21 : v 21 := u5x1 h.g12.c1330 b17 b66 b67 b24
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b58 : v 58 := u5x0 h.g20.c2874 b61 b70 b71 b64
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b1 : ¬ v 1 := u4x0 h.g2.c169 (neg2 b2) (neg2 b57) (neg2 b58)
  exact u3x3 h.g23.c3218 (neg2 b116) (neg2 b68) b1

theorem d8269 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 56 ∨ ¬ v 57 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : v 235 := u6x1 (d8175 v h) (neg2 b57) (neg2 b43) (neg2 b51) (neg2 b59) (neg2 b19)
  have b199 : v 199 := u7x3 (d8224 v h) (neg2 b56) (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  exact u5x5 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199) (neg2 b235)

theorem d8270 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 57 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b43 : ¬ v 43 := u8x0 (d8269 v h) (neg2 b56) (neg2 b57) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b54 : v 54 := u5x2 h.g19.c2484 b49 b53 b67 b68
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b199 : v 199 := u7x2 (d8258 v h) (neg2 b54) (neg2 b56) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b21 : v 21 := u5x1 h.g12.c1348 b17 b22 b67 b24
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b1 : v 1 := u4x0 (d8250 v h) (neg2 b225) b275 b274
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b63 : v 63 := u5x3 h.g21.c2898 b58 b61 b62 b64
  have b23 : v 23 := u5x0 h.g43.c5925 b127 (neg2 b180) b55 b235
  exact u4x4 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59) (neg2 b63)

theorem d8271 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 62 ∨ v 22 ∨ v 56 ∨ ¬ v 57 ∨ ¬ v 66 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b43 : ¬ v 43 := u6x2 (d8175 v h) (neg2 b57) b235 (neg2 b51) (neg2 b59) (neg2 b19)
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b1 : v 1 := u4x0 (d8250 v h) (neg2 b225) b275 b274
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b21 : v 21 := u5x1 h.g12.c1346 b17 b22 b67 b68
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b180 : v 180 := u2x1 h.g53.c7183 (neg2 b352)
  have b23 : v 23 := u5x0 h.g43.c5925 b127 (neg2 b180) b55 b235
  have b63 : ¬ v 63 := u4x3 h.g5.c493 (neg2 b19) (neg2 b23) (neg2 b59)
  have b64 : v 64 := u5x4 h.g21.c2898 b58 b61 b62 b63
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  exact u5x5 h.g44.c6259 b24 b127 b48 b56 b235

theorem d8272 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 235 ∨ v 199 ∨ ¬ v 57 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b23 : ¬ v 23 := u4x1 h.g5.c493 (neg2 b19) (neg2 b59) (neg2 b63)
  have b47 : ¬ v 47 := u4x1 h.g8.c734 (neg2 b41) (neg2 b57) (neg2 b63)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d8273 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 235 ∨ v 199 ∨ ¬ v 57 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  exact u7x7 (d7605 v h) b199 b235 b127 b17 (neg2 b58) b18 (neg2 b57)

theorem d8274 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 61 ∨ v 199 ∨ v 62 ∨ v 56 ∨ ¬ v 57 ∨ ¬ v 59 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b63 : ¬ v 63 := u7x0 (d8272 v h) b235 b199 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b58 : ¬ v 58 := u7x0 (d8273 v h) b235 b199 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b64 : v 64 := u5x4 h.g21.c2898 b58 b61 b62 b63
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  exact u5x5 h.g44.c6259 b24 b127 b48 b56 b235

theorem d8275 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b56 : ¬ v 56 := u9x0 (d8270 v h) (neg2 b57) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b90 : ¬ v 90 := u5x2 h.g19.c2477 b49 b53 b67 b56
  have b54 : v 54 := u5x2 h.g19.c2486 b49 b53 b67 b56
  have b186 : ¬ v 186 := u2x0 h.g28.c3665 b90
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b199 : ¬ v 199 := u12x0 (d8271 v h) b62 b22 b56 (neg2 b57) (neg2 b66) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b176 : ¬ v 176 := u5x2 h.g42.c5596 b22 b127 b199 b62
  have b46 : v 46 := u5x2 h.g42.c5605 b22 b127 b199 b62
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b43 : ¬ v 43 := u4x0 h.g8.c716 (neg2 b46) (neg2 b51) (neg2 b54)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b21 : v 21 := u5x1 h.g12.c1346 b17 b22 b67 b68
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b235 : v 235 := u9x0 (d8274 v h) b61 b199 b62 b56 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b188 : v 188 := u5x4 h.g28.c3689 (neg2 b189) b185 b186 b187
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b11 : ¬ v 11 := u11x2 (d8098 v h) b22 b62 (neg2 b88) b187 b56 b49 (neg2 b1) b199 (neg2 b189) b127
  have b41 : v 41 := u3x2 h.g28.c3687 (neg2 b188) (neg2 b88)
  have b38 : ¬ v 38 := u4x1 h.g7.c621 (neg2 b33) (neg2 b41) (neg2 b46)
  have b96 : ¬ v 96 := u5x4 h.g21.c2894 b58 b61 b62 (neg2 b95)
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u5x3 h.g41.c5482 b11 b38 b153 b62
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d8276 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 22 ∨ v 61 ∨ ¬ v 235 ∨ v 199 ∨ v 56 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b57 : ¬ v 57 := u8x0 (d8275 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b64 : v 64 := u5x4 h.g20.c2811 b57 b61 b62 b67
  have b68 : v 68 := u5x4 h.g20.c2809 b57 b61 b62 b67
  have b46 : v 46 := u5x2 h.g42.c5605 b22 b127 b199 b62
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b17 : ¬ v 17 := u11x3 (d8260 v h) (neg2 b235) b327 b383 b57 (neg2 b266) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b54 : ¬ v 54 := u4x3 h.g8.c716 (neg2 b43) (neg2 b46) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b51)
  exact u5x5 h.g19.c2486 b49 b53 b54 b67 b56

theorem d8277 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 1 ∨ v 56 ∨ ¬ v 2 ∨ v 53 ∨ v 55 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u5x0 h.g19.c2486 b53 b54 b67 b56
  have b50 : v 50 := u5x0 h.g19.c2573 b53 b54 b55 b56
  exact u4x4 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49) (neg2 b50)

theorem d8278 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 199 ∨ v 56 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b57 : ¬ v 57 := u8x0 (d8275 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b232 : ¬ v 232 := u3x0 h.g31.c3964 (neg2 b66) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b1 : v 1 := u4x0 (d7787 v h) b276 (neg2 b189) b274
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b54 : v 54 := u7x0 (d8277 v h) (neg2 b1) b56 (neg2 b2) b53 b55 b67
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b61 : v 61 := u13x2 (d8276 v h) b62 b22 (neg2 b235) b199 b56 b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b46 : v 46 := u5x2 h.g42.c5605 b22 b127 b199 b62
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b43 : ¬ v 43 := u4x0 h.g8.c716 (neg2 b46) (neg2 b51) (neg2 b54)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b17 : v 17 := u5x0 h.g12.c1346 b21 b22 b67 b68
  have b233 : v 233 := u5x3 h.g31.c3987 (neg2 b235) b231 b232 b234
  have b383 : v 383 := u11x2 (d8260 v h) (neg2 b235) b327 (neg2 b17) b57 (neg2 b266) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b184 : v 184 := u2x1 h.g56.c7440 (neg2 b383)
  have b355 : v 355 := u4x2 h.g53.c7224 (neg2 b95) b354 b356
  have b64 : ¬ v 64 := u8x0 (d8168 v h) (neg2 b184) b43 (neg2 b51) (neg2 b59) b35 b5 (neg2 b19)
  exact u3x3 h.g53.c7215 (neg2 b355) (neg2 b184) b64

theorem d8279 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 17 ∨ v 22 ∨ v 21 ∨ ¬ v 162 ∨ v 235 ∨ v 199 ∨ ¬ v 2 ∨ ¬ v 75 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u8x1 (d7819 v h) (neg2 b17) (neg2 b2) b235 (neg2 b1) b199 b127 (neg2 b19)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  exact u5x5 h.g13.c1430 b18 b21 b22 (neg2 b75) b72

theorem d8280 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 116 ∨ v 115 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b114 : ¬ v 114 := u3x0 h.g23.c3202 (neg2 b66) b1
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d8281 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 22 ∨ ¬ v 1 ∨ v 68 ∨ ¬ v 162 ∨ v 235 ∨ v 199 ∨ ¬ v 2 ∨ ¬ v 75 ∨ v 67 ∨ v 127 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u5x0 h.g12.c1346 b21 b22 b67 b68
  exact u11x11 (d8279 v h) (neg2 b1) (neg2 b17) b22 b21 (neg2 b162) b235 b199 (neg2 b2) (neg2 b75) b127 (neg2 b19)

theorem d8282 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 56 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u8x0 (d8275 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b235 : ¬ v 235 := u10x0 (d8278 v h) b199 b56 b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b43 : ¬ v 43 := u6x1 (d7795 v h) b235 (neg2 b19) (neg2 b51) b199 b127
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b1 : v 1 := u4x0 (d8280 v h) b116 b115 (neg2 b66)
  have b54 : v 54 := u7x0 (d8277 v h) (neg2 b1) b56 (neg2 b2) b53 b55 b67
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b21 : v 21 := u12x0 (d8281 v h) b22 (neg2 b1) b68 (neg2 b162) b235 b199 (neg2 b2) (neg2 b75) b67 b127 (neg2 b19)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  exact u5x5 h.g20.c2809 b57 b61 b62 b67 b68

theorem d8283 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 62 ∨ v 22 ∨ ¬ v 1 ∨ v 57 ∨ ¬ v 2 ∨ ¬ v 70 ∨ ¬ v 75 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b61 : v 61 := u5x1 h.g20.c2809 b57 b62 b67 b68
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b17 : v 17 := u5x0 h.g12.c1346 b21 b22 b67 b68
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b72 : v 72 := u5x4 h.g13.c1430 b18 b21 b22 (neg2 b75)
  have b24 : v 24 := u5x4 h.g13.c1432 b18 b21 b22 (neg2 b75)
  have b6 : v 6 := u3x2 h.g26.c3517 (neg2 b162) (neg2 b72)
  have b16 : ¬ v 16 := u4x1 h.g2.c214 (neg2 b6) (neg2 b19) (neg2 b24)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  exact u5x5 h.g10.c1095 b3 b10 (neg2 b70) b67 b16

theorem d8284 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u8x0 (d8275 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b199 : v 199 := u9x0 (d8282 v h) b56 b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b1 : v 1 := u4x0 (d8250 v h) (neg2 b225) b275 b274
  have b54 : v 54 := u7x0 (d8277 v h) (neg2 b1) b56 (neg2 b2) b53 b55 b67
  have b22 : ¬ v 22 := u4x1 h.g5.c464 (neg2 b19) (neg2 b51) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g9.c772 (neg2 b51) (neg2 b54) (neg2 b59)
  have b162 : ¬ v 162 := u12x0 (d8283 v h) b62 b22 (neg2 b1) b57 (neg2 b2) (neg2 b70) (neg2 b75) b67 (neg2 b59) b5 (neg2 b19)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b64 : ¬ v 64 := u7x0 (d8176 v h) b235 (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b61 : v 61 := u5x1 h.g20.c2811 b57 b62 b67 b64
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d8285 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 22 ∨ ¬ v 1 ∨ v 24 ∨ ¬ v 2 ∨ ¬ v 75 ∨ v 67 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u5x0 h.g12.c1348 b21 b22 b67 b24
  have b18 : v 18 := u5x0 h.g13.c1432 b21 b22 (neg2 b75) b24
  exact u4x4 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17) (neg2 b18)

theorem d8286 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 62 ∨ v 22 ∨ ¬ v 56 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b54 : ¬ v 54 := u4x1 h.g9.c772 (neg2 b51) (neg2 b59) (neg2 b62)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : v 199 := u7x3 (d8224 v h) (neg2 b56) (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b46 : ¬ v 46 := u4x1 h.g8.c744 (neg2 b43) (neg2 b59) (neg2 b62)
  exact u5x5 h.g42.c5609 b22 b127 b46 b54 b235

theorem d8287 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 1 ∨ ¬ v 56 ∨ v 57 ∨ ¬ v 66 ∨ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b21 : v 21 := u7x0 (d8285 v h) b22 (neg2 b1) b24 (neg2 b2) (neg2 b75) b67
  have b61 : ¬ v 61 := u4x3 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59)
  have b62 : v 62 := u5x2 h.g20.c2811 b57 b61 b67 b64
  have b94 : ¬ v 94 := u5x2 h.g20.c2802 b57 b61 b67 b64
  have b54 : ¬ v 54 := u4x1 h.g9.c772 (neg2 b51) (neg2 b59) (neg2 b62)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b43 : ¬ v 43 := u9x0 (d8286 v h) (neg2 b62) b22 (neg2 b56) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b49 : v 49 := u5x0 h.g19.c2484 b53 b54 b67 b68
  have b15 : ¬ v 15 := u4x1 h.g1.c147 (neg2 b1) (neg2 b49) (neg2 b56)
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b182 : ¬ v 182 := u3x0 h.g27.c3641 (neg2 b66) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3873 (neg2 b66) b15
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d8288 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 255 ∨ v 219 ∨ v 183 ∨ v 253 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b182 : ¬ v 182 := u3x0 h.g27.c3641 (neg2 b66) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3873 (neg2 b66) b15
  have b254 : ¬ v 254 := u3x0 h.g33.c4105 (neg2 b66) b15
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d8289 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b57 : ¬ v 57 := u8x0 (d8275 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b56 : v 56 := u8x0 (d8284 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b15 : v 15 := u6x0 (d8288 v h) b255 b219 b183 b253 (neg2 b66)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b22 : v 22 := u11x0 (d8287 v h) (neg2 b1) (neg2 b56) b57 (neg2 b66) b53 (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b54 : ¬ v 54 := u4x3 h.g5.c464 (neg2 b19) (neg2 b22) (neg2 b51)
  have b61 : v 61 := u5x1 h.g20.c2811 b57 b62 b67 b64
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b49 : ¬ v 49 := u4x2 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b56)
  have b68 : v 68 := u5x4 h.g19.c2490 b49 b53 b54 b55
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b199 : v 199 := u7x3 (d8224 v h) (neg2 b56) (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d8290 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b66 : v 66 := u8x0 (d8268 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b56 : v 56 := u8x0 (d8284 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b1 : ¬ v 1 := u8x0 (d8289 v h) b53 (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b116 : v 116 := u4x1 (d8280 v h) b1 b115 (neg2 b66)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b199 : v 199 := u7x3 (d8224 v h) (neg2 b56) (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d8291 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 1 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d8292 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 24 ∨ v 64 ∨ ¬ v 56 ∨ v 21 ∨ v 61 ∨ ¬ v 53 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u5x2 h.g44.c6255 b24 b127 b199 b64
  have b45 : v 45 := u5x2 h.g40.c5280 b21 b127 b199 b61
  exact u4x4 h.g8.c725 (neg2 b45) (neg2 b48) (neg2 b53) (neg2 b56)

theorem d8293 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 43 ∨ ¬ v 1 ∨ v 235 ∨ v 24 ∨ v 64 ∨ v 21 ∨ v 61 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b22 : v 22 := u7x1 (d8285 v h) b21 (neg2 b1) b24 (neg2 b2) (neg2 b75) b67
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b57 : v 57 := u5x0 h.g20.c2811 b61 b62 b67 b64
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b74 : ¬ v 74 := u5x2 h.g12.c1339 b17 b21 b67 b24
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b63 : v 63 := u5x3 h.g21.c2898 b58 b61 b62 b64
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d8294 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 24 ∨ v 64 ∨ v 21 ∨ v 61 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b17 : v 17 := u5x0 h.g12.c1330 b21 b66 b67 b24
  exact u4x4 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57) (neg2 b59)

theorem d8295 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b64 : ¬ v 64 := u4x3 h.g9.c774 (neg2 b51) (neg2 b56) (neg2 b59)
  have b24 : ¬ v 24 := u4x1 h.g5.c466 (neg2 b19) (neg2 b51) (neg2 b56)
  have b199 : v 199 := u8x0 (d8292 v h) b24 b64 (neg2 b56) b21 b61 (neg2 b53) b127
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b66 : v 66 := u8x0 (d8294 v h) b24 b64 b21 b61 b67 (neg2 b59) (neg2 b19)
  have b43 : v 43 := u14x1 (d8293 v h) (neg2 b66) (neg2 b1) b235 b24 b64 b21 b61 (neg2 b51) b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b57 : ¬ v 57 := u8x2 (d8269 v h) (neg2 b43) (neg2 b56) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b62 : v 62 := u5x2 h.g20.c2811 b57 b61 b67 b64
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  exact u9x9 (d8286 v h) (neg2 b43) (neg2 b62) b22 (neg2 b56) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)

theorem d8296 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b66 : v 66 := u8x0 (d8294 v h) b24 b64 b21 b61 b67 (neg2 b59) (neg2 b19)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b22 : v 22 := u7x1 (d8285 v h) b21 (neg2 b1) b24 (neg2 b2) (neg2 b75) b67
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b57 : v 57 := u5x0 h.g20.c2811 b61 b62 b67 b64
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2898 b58 b61 b62 b64
  have b71 : v 71 := u5x3 h.g21.c2892 b58 b61 b62 b64
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  have b68 : ¬ v 68 := u4x3 (d7887 v h) (neg2 b66) b13 b5
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  exact u5x5 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71) b68

theorem d8297 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 57 ∨ ¬ v 66 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b63 : v 63 := u5x3 h.g21.c2898 b58 b61 b62 b64
  have b71 : v 71 := u5x3 h.g21.c2892 b58 b61 b62 b64
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  have b68 : ¬ v 68 := u4x3 (d7887 v h) (neg2 b66) b13 b5
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  exact u5x5 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71) b68

theorem d8298 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 66 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ v 302 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b62 : v 62 := u9x0 (d8297 v h) (neg2 b57) (neg2 b66) b64 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b59) b5
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b68 : v 68 := u5x4 h.g12.c1346 b17 b21 b22 b67
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  have b301 : ¬ v 301 := u2x0 h.g48.c6761 b140
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b303 : ¬ v 303 := u2x0 h.g48.c6777 b212
  have b304 : v 304 := u5x4 h.g48.c6793 (neg2 b66) b301 b302 b303
  exact u2x2 h.g48.c6785 (neg2 b304) b248

theorem d8299 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 62 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b54 : ¬ v 54 := u4x1 h.g9.c772 (neg2 b51) (neg2 b59) (neg2 b62)
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : v 199 := u7x4 (d7808 v h) (neg2 b53) b61 (neg2 b43) (neg2 b51) b127 (neg2 b19)
  have b46 : ¬ v 46 := u4x1 h.g8.c744 (neg2 b43) (neg2 b59) (neg2 b62)
  have b235 : ¬ v 235 := u5x4 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199)
  exact u5x5 h.g42.c5609 b22 b127 b46 b54 b235

theorem d8300 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b302 : ¬ v 302 := u3x0 h.g48.c6772 (neg2 b163) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b57 : ¬ v 57 := u11x0 (d8298 v h) (neg2 b66) b64 (neg2 b1) (neg2 b53) (neg2 b51) b67 (neg2 b59) b302 b5 (neg2 b19)
  have b62 : v 62 := u5x2 h.g20.c2811 b57 b61 b67 b64
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b43 : ¬ v 43 := u8x0 (d8299 v h) (neg2 b62) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b17 : v 17 := u5x0 h.g12.c1349 b21 b22 (neg2 b75) b68
  have b6 : ¬ v 6 := u7x1 (d8160 v h) (neg2 b17) (neg2 b19) b68 b67 (neg2 b53) (neg2 b51)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  exact u5x5 h.g13.c1430 b18 b21 b22 (neg2 b75) b72

theorem d8301 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 22 ∨ v 209 ∨ ¬ v 68 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b75 : v 75 := u4x0 (d7890 v h) b11 b5 (neg2 b68)
  have b247 : ¬ v 247 := u3x0 h.g32.c4063 (neg2 b68) b11
  have b175 : ¬ v 175 := u3x0 h.g27.c3599 (neg2 b68) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3831 (neg2 b68) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b176 : ¬ v 176 := u4x0 h.g27.c3606 b173 b174 b175
  have b212 : ¬ v 212 := u4x0 h.g30.c3838 b209 b210 b211
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d8303 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 62 ∨ v 22 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6476 (neg2 b176) b22
  have b54 : v 54 := u5x3 h.g42.c5602 b22 b127 (neg2 b176) b62
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  exact u4x4 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b51) (neg2 b54)

theorem d8304 (v : Nat → Prop) (h : Inputs v) : v 212 ∨ v 186 ∨ v 319 ∨ v 312 ∨ v 187 ∨ v 310 ∨ v 62 ∨ v 76 ∨ ¬ v 57 ∨ v 64 ∨ ¬ v 1 ∨ v 61 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : ¬ v 212 := fun z => rejected (Or.inl z)
  have b186 : ¬ v 186 := fun z => rejected (Or.inr (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b83 : ¬ v 83 := u5x3 h.g16.c1927 b35 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b33 : ¬ v 33 := u4x2 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b39)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b58 : v 58 := u5x0 h.g21.c2898 b61 b62 b63 b64
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b18 : ¬ v 18 := u4x0 h.g5.c484 (neg2 b19) (neg2 b58) (neg2 b59)
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b235 : v 235 := u8x0 (d7563 v h) b127 b50 b18 b17 (neg2 b58) b49 (neg2 b57)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  exact u5x5 h.g36.c4674 b5 b35 (neg2 b163) b189 (neg2 b235)

theorem d8305 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 187 ∨ v 22 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b66 : ¬ v 66 := u9x0 (d8300 v h) b64 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b11 : v 11 := u5x0 (d8301 v h) b22 b209 (neg2 b68) b5
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b176 : ¬ v 176 := u6x0 (d8303 v h) b62 b22 (neg2 b51) (neg2 b163) b127
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b56 : ¬ v 56 := u7x0 (d8295 v h) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b319 : ¬ v 319 := u2x0 h.g50.c6909 b248
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b186 : ¬ v 186 := u2x0 h.g28.c3665 b90
  have b212 : v 212 := u17x0 (d8304 v h) b186 b319 b312 b187 b310 b62 b76 (neg2 b57) b64 (neg2 b1) b61 (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b46 : v 46 := u5x2 h.g42.c5608 b22 b127 (neg2 b212) b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b199 : ¬ v 199 := u5x3 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b235)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b88 : ¬ v 88 := u11x3 (d8098 v h) b22 b62 (neg2 b11) b187 b56 b49 (neg2 b1) b199 (neg2 b189) b127
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b43 : ¬ v 43 := u7x2 (d7808 v h) (neg2 b53) b61 (neg2 b51) b199 b127 (neg2 b19)
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  exact u5x5 h.g18.c2252 b43 b73 b74 (neg2 b87) b76

theorem d8306 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 248 ∨ ¬ v 75 ∨ v 62 ∨ ¬ v 11 ∨ v 22 ∨ v 49 ∨ v 17 ∨ ¬ v 1 ∨ v 21 ∨ v 61 ∨ ¬ v 53 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7089 (neg2 b248) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b46 : v 46 := u5x2 h.g42.c5608 b22 b127 (neg2 b212) b62
  have b92 : v 92 := u2x1 h.g30.c3830 (neg2 b211)
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7422 (neg2 b180) b55
  have b199 : ¬ v 199 := u5x3 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b235)
  have b381 : v 381 := u4x3 h.g55.c7431 (neg2 b92) b379 b380
  have b45 : v 45 := u5x2 h.g40.c5280 b21 b127 b199 b61
  have b54 : v 54 := u3x2 h.g55.c7429 (neg2 b381) (neg2 b248)
  exact u4x4 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53) (neg2 b54)

theorem d8307 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 187 ∨ v 62 ∨ ¬ v 11 ∨ v 22 ∨ v 49 ∨ ¬ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b56 : ¬ v 56 := u7x0 (d8295 v h) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b199 : ¬ v 199 := u5x3 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b235)
  have b88 : ¬ v 88 := u11x3 (d8098 v h) b22 b62 (neg2 b11) b187 b56 b49 (neg2 b1) b199 (neg2 b189) b127
  have b43 : ¬ v 43 := u7x2 (d7808 v h) (neg2 b53) b61 (neg2 b51) b199 b127 (neg2 b19)
  have b46 : v 46 := u5x2 h.g42.c5605 b22 b127 b199 b62
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  exact u4x4 h.g53.c7174 (neg2 b87) b348 b349 b350

theorem d8308 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 22 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b53 : v 53 := u7x0 (d8290 v h) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b66 : ¬ v 66 := u9x0 (d8300 v h) b64 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b11 : v 11 := u5x0 (d8301 v h) b22 b209 (neg2 b68) b5
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b176 : ¬ v 176 := u6x0 (d8303 v h) b62 b22 (neg2 b51) (neg2 b163) b127
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b56 : ¬ v 56 := u7x0 (d8295 v h) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b248 : v 248 := u11x0 (d8305 v h) b187 b22 b64 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b212 : ¬ v 212 := u16x0 (d8306 v h) (neg2 b248) (neg2 b75) b62 (neg2 b11) b22 b49 b17 (neg2 b1) b21 b61 (neg2 b53) b55 (neg2 b163) b35 b5
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b235 : ¬ v 235 := u13x0 (d8307 v h) b187 b62 (neg2 b11) b22 b49 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b199 : v 199 := u9x2 (d8274 v h) b235 b61 b62 b56 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b43 : ¬ v 43 := u6x2 (d8175 v h) (neg2 b57) b235 (neg2 b51) (neg2 b59) (neg2 b19)
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d8309 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 75 ∨ ¬ v 11 ∨ v 76 ∨ ¬ v 57 ∨ ¬ v 1 ∨ ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b43 : ¬ v 43 := u6x2 (d8175 v h) (neg2 b57) b235 (neg2 b51) (neg2 b59) (neg2 b19)
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d8310 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b53 : v 53 := u7x0 (d8290 v h) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b66 : ¬ v 66 := u9x0 (d8300 v h) b64 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b11 : v 11 := u5x0 (d8301 v h) b22 b209 (neg2 b68) b5
  have b75 : ¬ v 75 := u10x0 (d8308 v h) b22 b64 (neg2 b1) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b33 : ¬ v 33 := u4x2 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b38)
  have b235 : v 235 := u9x0 (d8309 v h) b75 (neg2 b11) b76 (neg2 b57) (neg2 b1) (neg2 b51) (neg2 b59) (neg2 b19)
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d8311 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 15 ∨ ¬ v 11 ∨ ¬ v 68 ∨ v 76 ∨ v 17 ∨ ¬ v 57 ∨ ¬ v 24 ∨ v 64 ∨ ¬ v 1 ∨ v 56 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b360 : ¬ v 360 := u3x0 h.g53.c7252 (neg2 b235) b5
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b40 : v 40 := u5x1 h.g44.c6135 b15 b153 b56 b64
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b23 : ¬ v 23 := u4x0 h.g5.c420 (neg2 b24) (neg2 b39) (neg2 b40)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b74 : v 74 := u4x0 (d7879 v h) b13 b5 b15
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b216 : ¬ v 216 := u3x1 h.g53.c7248 (neg2 b359) b13
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b180 : ¬ v 180 := u5x2 h.g43.c5927 b23 b127 b55 b63
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  exact u4x4 h.g33.c4095 (neg2 b252) b249 b250 b251

theorem d8312 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 64 ∨ ¬ v 1 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b22 : v 22 := u9x0 (d8310 v h) b64 (neg2 b1) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b53 : v 53 := u7x0 (d8290 v h) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b66 : ¬ v 66 := u9x0 (d8300 v h) b64 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b24 : v 24 := u9x0 (d8296 v h) b64 (neg2 b1) (neg2 b53) (neg2 b51) b67 (neg2 b59) b5 (neg2 b19)
  have b56 : ¬ v 56 := u7x0 (d8295 v h) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b15 : ¬ v 15 := u4x1 h.g0.c55 (neg2 b11) (neg2 b22) (neg2 b24)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b357 : ¬ v 357 := u2x0 h.g53.c7225 b148
  have b235 : ¬ v 235 := u15x0 (d8311 v h) b15 (neg2 b11) (neg2 b68) b76 b17 (neg2 b57) (neg2 b24) b64 (neg2 b1) b56 b55 (neg2 b163) b35 b5
  have b199 : v 199 := u9x2 (d8274 v h) b235 b61 b62 b56 (neg2 b57) (neg2 b59) b127 (neg2 b19)
  have b43 : ¬ v 43 := u6x2 (d8175 v h) (neg2 b57) b235 (neg2 b51) (neg2 b59) (neg2 b19)
  have b153 : ¬ v 153 := u5x2 h.g33.c4218 b17 b127 b49 b235
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b40 : v 40 := u5x1 h.g44.c6135 b15 b153 b56 b64
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b360 : v 360 := u5x4 h.g53.c7257 (neg2 b68) b357 b358 b359
  have b38 : ¬ v 38 := u4x2 h.g5.c419 (neg2 b22) (neg2 b24) (neg2 b40)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b63 : ¬ v 63 := u4x3 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57)
  have b23 : ¬ v 23 := u4x0 h.g5.c420 (neg2 b24) (neg2 b39) (neg2 b40)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b74 : v 74 := u4x0 (d7879 v h) b13 b5 b15
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b252 : ¬ v 252 := u3x1 h.g53.c7256 (neg2 b360) b13
  have b180 : ¬ v 180 := u5x2 h.g43.c5927 b23 b127 b55 b63
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d8313 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 1 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : v 53 := u7x0 (d8290 v h) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b56 : ¬ v 56 := u7x0 (d8295 v h) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b66 : ¬ v 66 := u9x0 (d8300 v h) b64 (neg2 b1) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b76 : ¬ v 76 := u5x4 h.g12.c1329 b17 b21 b66 b67
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b22 : v 22 := u9x0 (d8310 v h) b64 (neg2 b1) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  have b54 : ¬ v 54 := u4x3 h.g5.c464 (neg2 b19) (neg2 b22) (neg2 b51)
  have b11 : ¬ v 11 := u9x0 (d8312 v h) b64 (neg2 b1) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b75 : v 75 := u4x0 (d7890 v h) b11 b5 (neg2 b68)
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b58 : v 58 := u5x0 h.g21.c2898 b61 b62 b63 b64
  have b60 : v 60 := u5x0 h.g22.c3060 b61 b62 b63 b64
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  have b2 : ¬ v 2 := u4x1 h.g2.c169 (neg2 b1) (neg2 b57) (neg2 b58)
  have b7 : ¬ v 7 := u4x1 h.g2.c171 (neg2 b1) (neg2 b57) (neg2 b60)
  have b20 : ¬ v 20 := u4x1 h.g5.c490 (neg2 b19) (neg2 b59) (neg2 b60)
  have b69 : v 69 := u5x1 h.g19.c2519 b50 b54 b55 b56
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b112 : ¬ v 112 := u3x0 h.g22.c3185 (neg2 b68) b7
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  exact u3x3 h.g22.c3170 (neg2 b110) (neg2 b70) b8

theorem d8314 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 64 ∨ ¬ v 1 ∨ v 21 ∨ v 67 ∨ ¬ v 59 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b66 : v 66 := u5x2 h.g12.c1330 b17 b21 b67 b24
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b75 : v 75 := u4x0 (d7882 v h) (neg2 b66) b15 b5
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  exact u6x6 (d8288 v h) b15 b255 b219 b183 b253 (neg2 b66)

theorem d8315 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 64 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : v 235 := u7x1 (d8176 v h) (neg2 b64) (neg2 b43) (neg2 b51) (neg2 b59) b127 (neg2 b19)
  have b199 : v 199 := u7x4 (d7808 v h) (neg2 b53) b61 (neg2 b43) (neg2 b51) b127 (neg2 b19)
  exact u5x5 h.g36.c4677 b5 b35 (neg2 b163) (neg2 b199) (neg2 b235)

theorem d8317 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 161 ∨ v 43 ∨ v 57 ∨ v 61 ∨ v 67 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d8318 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 70 ∨ v 43 ∨ v 57 ∨ ¬ v 64 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b17 : v 17 := u5x0 h.g12.c1330 b21 b66 b67 b24
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b6 : v 6 := u6x1 (d8155 v h) (neg2 b70) b162 b43 (neg2 b163) b5
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  exact u5x5 h.g10.c1095 b3 b10 (neg2 b70) b67 b16

theorem d8319 (v : Nat → Prop) (h : Inputs v) : v 161 ∨ v 43 ∨ ¬ v 64 ∨ ¬ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b161 : ¬ v 161 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b57 : ¬ v 57 := u8x0 (d8314 v h) (neg2 b64) (neg2 b1) b21 b67 (neg2 b59) b5 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u8x0 (d8317 v h) b161 b43 b57 b61 b67 (neg2 b163) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b66 : v 66 := u12x0 (d8318 v h) (neg2 b70) b43 b57 (neg2 b64) (neg2 b53) (neg2 b51) b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b2 : v 2 := u3x2 h.g22.c3103 (neg2 b102) (neg2 b66)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b22 : v 22 := u7x1 (d8285 v h) b21 (neg2 b1) b24 (neg2 b2) (neg2 b75) b67
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b62 : ¬ v 62 := u4x3 h.g5.c492 (neg2 b19) (neg2 b22) (neg2 b59)
  exact u5x5 h.g20.c2809 b57 b61 b62 b67 b68

theorem d8320 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : v 53 := u7x0 (d8290 v h) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b64 : v 64 := u8x0 (d8313 v h) (neg2 b1) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b57 : ¬ v 57 := u8x0 (d8314 v h) (neg2 b64) (neg2 b1) b21 b67 (neg2 b59) b5 (neg2 b19)
  have b43 : ¬ v 43 := u8x0 (d8315 v h) (neg2 b64) (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b161 : v 161 := u11x0 (d8319 v h) b43 (neg2 b64) (neg2 b1) (neg2 b53) (neg2 b51) b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b17 : v 17 := u5x0 h.g12.c1339 b21 (neg2 b74) b67 b24
  have b70 : ¬ v 70 := u12x1 (d8318 v h) b66 b43 b57 (neg2 b64) (neg2 b53) (neg2 b51) b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b71 : v 71 := u5x3 h.g12.c1420 b18 b21 (neg2 b74) b24
  exact u3x3 h.g26.c3509 (neg2 b161) (neg2 b71) b6

theorem d8321 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 57 ∨ ¬ v 64 ∨ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b43 : ¬ v 43 := u7x2 (d7808 v h) (neg2 b53) b61 (neg2 b51) b199 b127 (neg2 b19)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b70 : ¬ v 70 := u12x1 (d8318 v h) b66 b43 b57 (neg2 b64) (neg2 b53) (neg2 b51) b67 (neg2 b59) (neg2 b163) b5 (neg2 b19)
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b161 : v 161 := u8x1 (d8317 v h) (neg2 b106) b43 b57 b61 b67 (neg2 b163) b5
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d8322 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ v 43 ∨ v 1 ∨ ¬ v 163 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b116 : v 116 := u4x1 (d8280 v h) b1 b115 (neg2 b66)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g26.c3520 (neg2 b162) (neg2 b84) b35

theorem d8323 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 1 ∨ ¬ v 53 ∨ ¬ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b43 : ¬ v 43 := u7x2 (d7808 v h) (neg2 b53) b61 (neg2 b51) b199 b127 (neg2 b19)
  have b66 : ¬ v 66 := u6x0 (d8322 v h) b43 b1 (neg2 b163) b35 b5
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b24 : ¬ v 24 := u4x1 h.g5.c494 (neg2 b19) (neg2 b59) (neg2 b64)
  have b17 : v 17 := u5x0 h.g12.c1330 b21 b66 b67 b24
  have b57 : v 57 := u10x1 (d8321 v h) b66 (neg2 b64) b1 (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  exact u4x4 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57) (neg2 b59)

theorem d8324 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 116 ∨ v 162 ∨ v 17 ∨ ¬ v 57 ∨ v 43 ∨ v 113 ∨ ¬ v 59 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b6 : v 6 := u6x1 (d8155 v h) (neg2 b70) b162 b43 (neg2 b163) b5
  have b3 : v 3 := u3x2 h.g23.c3203 (neg2 b114) (neg2 b70)
  exact u4x4 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57) (neg2 b59)

theorem d8325 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b53 : v 53 := u7x0 (d8290 v h) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b61 : ¬ v 61 := u4x3 h.g9.c771 (neg2 b51) (neg2 b53) (neg2 b59)
  have b21 : ¬ v 21 := u4x1 h.g5.c463 (neg2 b19) (neg2 b51) (neg2 b53)
  have b1 : ¬ v 1 := u7x0 (d8320 v h) (neg2 b51) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b43 : ¬ v 43 := u7x2 (d7808 v h) (neg2 b53) b61 (neg2 b51) b199 b127 (neg2 b19)
  have b66 : ¬ v 66 := u6x0 (d8322 v h) b43 b1 (neg2 b163) b35 b5
  have b64 : ¬ v 64 := u8x0 (d8323 v h) b1 (neg2 b53) (neg2 b51) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : v 57 := u5x0 h.g20.c2793 b61 b66 b67 b64
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  have b68 : v 68 := u5x4 h.g12.c1328 b17 b21 b66 b67
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b116 : ¬ v 116 := u3x0 h.g23.c3218 (neg2 b68) b1
  have b107 : ¬ v 107 := u10x0 (d8324 v h) b116 b162 b17 (neg2 b57) b43 b113 (neg2 b59) (neg2 b163) b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g26.c3512 (neg2 b161) (neg2 b83) b35

theorem d8326 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 352 ∨ v 380 ∨ ¬ v 225 ∨ v 324 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b90 : v 90 := u5x4 (d8196 v h) b49 b352 b380 (neg2 b225)
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d8327 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 17 ∨ ¬ v 53 ∨ v 199 ∨ ¬ v 49 ∨ v 235 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b42 : ¬ v 42 := u4x0 h.g8.c710 (neg2 b45) (neg2 b50) (neg2 b53)
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d8328 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 50 ∨ v 51 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  have b102 : ¬ v 102 := u3x0 h.g22.c3108 (neg2 b90) b50
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  exact u2x2 (d7533 v h) (neg2 b107) b102

theorem d8329 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 90 ∨ v 50 ∨ ¬ v 17 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b353 : ¬ v 353 := u3x0 h.g53.c7193 (neg2 b230) b50
  have b381 : ¬ v 381 := u3x0 h.g55.c7425 (neg2 b230) b50
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d8330 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 70 ∨ v 50 ∨ v 21 ∨ ¬ v 208 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b381 : ¬ v 381 := u3x0 h.g55.c7425 (neg2 b230) b50
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  exact u2x2 h.g29.c3805 (neg2 b207) b92

theorem d8331 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 1 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u8x0 (d8191 v h) (neg2 b49) b55 b199 b235 b51 (neg2 b53) b127
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b54 : ¬ v 54 := u7x0 (d8192 v h) (neg2 b17) (neg2 b49) b199 b235 (neg2 b53) b127
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b50 : ¬ v 50 := u7x0 (d8327 v h) (neg2 b17) (neg2 b53) b199 (neg2 b49) b235 b127
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b101 : ¬ v 101 := u8x0 (d8329 v h) b90 b50 (neg2 b17) b51 (neg2 b163) b35 (neg2 b19)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u9x0 (d8330 v h) (neg2 b70) b50 b21 (neg2 b208) b51 (neg2 b163) b35 b105
  have b3 : ¬ v 3 := u4x0 h.g2.c198 (neg2 b6) (neg2 b17) (neg2 b19)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b56 : v 56 := u5x4 h.g19.c2519 b50 b69 b54 b55
  have b24 : ¬ v 24 := u4x1 h.g5.c455 (neg2 b17) (neg2 b49) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c725 (neg2 b45) (neg2 b53) (neg2 b56)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d8332 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 64 ∨ v 1 ∨ v 51 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u5x0 h.g35.c4456 b127 (neg2 b158) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b66 : v 66 := u5x2 h.g20.c2793 b57 b61 b67 b64
  exact u6x6 (d8322 v h) (neg2 b66) b43 b1 (neg2 b163) b35 b5

theorem d8333 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 57 ∨ v 64 ∨ v 1 ∨ v 235 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b67 : ¬ v 67 := u5x0 (d8245 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : v 66 := u5x2 h.g20.c2793 b57 b61 b67 b64
  have b62 : v 62 := u5x2 h.g20.c2811 b57 b61 b67 b64
  have b43 : v 43 := u6x1 (d8322 v h) (neg2 b66) b1 (neg2 b163) b35 b5
  have b22 : ¬ v 22 := u4x1 h.g5.c492 (neg2 b19) (neg2 b59) (neg2 b62)
  have b46 : ¬ v 46 := u4x1 h.g8.c744 (neg2 b43) (neg2 b59) (neg2 b62)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d8334 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 17 ∨ v 64 ∨ v 1 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b61 : v 61 := u9x0 (d8333 v h) b57 b64 b1 b235 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b53 : ¬ v 53 := u7x0 (d8331 v h) b1 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : v 3 := u10x0 (d8332 v h) (neg2 b70) (neg2 b17) b64 b1 b51 (neg2 b163) b35 b5 (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b50 : v 50 := u9x2 (d8330 v h) b6 (neg2 b70) b21 (neg2 b208) b51 (neg2 b163) b35 b105
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b76 : v 76 := u5x4 h.g19.c2634 b51 b53 b74 b55
  have b229 : v 229 := u5x4 h.g31.c3954 (neg2 b230) b226 b227 b228
  exact u3x3 h.g31.c3949 (neg2 b229) (neg2 b76) b18

theorem d8335 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 64 ∨ v 1 ∨ v 55 ∨ ¬ v 163 ∨ v 35 ∨ v 5 ∨ ¬ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u7x0 (d8331 v h) b1 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b51 : ¬ v 51 := u6x0 (d8325 v h) b55 (neg2 b163) b35 b5 (neg2 b19)
  have b225 : v 225 := u5x4 h.g36.c4679 b5 b35 (neg2 b163) b51
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b235 : ¬ v 235 := u5x4 h.g36.c4680 b5 b35 (neg2 b163) b51
  have b59 : v 59 := u5x0 (d8165 v h) (neg2 b163) b35 b5 (neg2 b19)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b61 : v 61 := u9x0 (d8333 v h) b57 b64 b1 b235 (neg2 b163) b35 b5 (neg2 b19)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  have b311 : ¬ v 311 := u3x0 h.g49.c6848 (neg2 b208) b21
  have b102 : ¬ v 102 := u9x0 (d8334 v h) (neg2 b17) b64 b1 b55 (neg2 b163) b35 b5 (neg2 b19)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b90 : ¬ v 90 := u3x1 h.g22.c3141 (neg2 b106) b51
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b50 : v 50 := u8x2 (d8329 v h) (neg2 b101) b90 (neg2 b17) b51 (neg2 b163) b35 (neg2 b19)
  have b262 : ¬ v 262 := u3x0 h.g45.c6440 (neg2 b163) b6
  have b230 : v 230 := u5x4 h.g37.c4760 b6 b35 (neg2 b163) b51
  have b18 : ¬ v 18 := u4x1 h.g5.c449 (neg2 b17) (neg2 b49) (neg2 b50)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b312 : ¬ v 312 := u3x0 h.g49.c6853 (neg2 b230) b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b56 : v 56 := u5x4 h.g20.c2654 b51 b53 b54 b55
  have b24 : ¬ v 24 := u4x1 h.g5.c455 (neg2 b17) (neg2 b49) (neg2 b56)
  have b48 : ¬ v 48 := u4x1 h.g8.c713 (neg2 b42) (neg2 b50) (neg2 b56)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

end Cached8101.EightSquare
