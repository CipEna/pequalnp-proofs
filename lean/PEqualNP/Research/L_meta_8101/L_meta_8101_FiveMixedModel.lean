import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveMixedRup00
namespace Cached8101.FiveSixSeven

structure Model where
  edge : Fin 6 → Fin 7 → Prop
  client : Fin 6 → Fin 2 → Prop
  loc : Fin 5 → Fin 3 → Prop

def ptag (p : Fin 5) : Fin 6 := Fin.castAdd 1 p
def ltag (p : Fin 5) : Fin 7 := Fin.castAdd 2 p
def extra (r : Fin 2) : Fin 7 := Fin.natAdd 5 r
def backupHit (m : Model) (t : Fin 6) (p : Fin 5) (r : Fin 2) :=
  m.client (ptag p) r ∧ ¬m.client t r ∧ m.edge t (extra r)
structure Rules (m : Model) : Prop where
  square : ∀ p q l b, p ≠ q → l ≠ b → ¬m.edge p l ∨ ¬m.edge p b ∨ ¬m.edge q l ∨ ¬m.edge q b
  supply : ∀ t p, t ≠ ptag p → m.edge t (ltag p) ∨ backupHit m t p 0 ∨ backupHit m t p 1
  someLoc : ∀ p, m.loc p 0 ∨ m.loc p 1 ∨ m.loc p 2
  pureLoc : ∀ p q, q ≠ ptag p → m.loc p 2 → m.edge q (ltag p)
  useLoc : ∀ p (r : Fin 2), m.loc p (Fin.castAdd 1 r) → m.client (ptag p) r
  otherLoc : ∀ p q (r : Fin 2), q ≠ ptag p → m.loc p (Fin.castAdd 1 r) → m.client q r → m.edge q (ltag p)

def value (m : Model) (n : Nat) : Prop := match n with
  | 1 => m.edge 0 0
  | 2 => m.edge 0 1
  | 3 => m.edge 1 0
  | 4 => m.edge 1 1
  | 5 => m.edge 0 2
  | 6 => m.edge 1 2
  | 7 => m.edge 0 3
  | 8 => m.edge 1 3
  | 9 => m.edge 0 4
  | 10 => m.edge 1 4
  | 11 => m.edge 0 5
  | 12 => m.edge 1 5
  | 13 => m.edge 0 6
  | 14 => m.edge 1 6
  | 15 => m.edge 2 0
  | 16 => m.edge 2 1
  | 17 => m.edge 2 2
  | 18 => m.edge 2 3
  | 19 => m.edge 2 4
  | 20 => m.edge 2 5
  | 21 => m.edge 2 6
  | 22 => m.edge 3 0
  | 23 => m.edge 3 1
  | 24 => m.edge 3 2
  | 25 => m.edge 3 3
  | 26 => m.edge 3 4
  | 27 => m.edge 3 5
  | 28 => m.edge 3 6
  | 29 => m.edge 4 0
  | 30 => m.edge 4 1
  | 31 => m.edge 4 2
  | 32 => m.edge 4 3
  | 33 => m.edge 4 4
  | 34 => m.edge 4 5
  | 35 => m.edge 4 6
  | 36 => m.edge 5 0
  | 37 => m.edge 5 1
  | 38 => m.edge 5 2
  | 39 => m.edge 5 3
  | 40 => m.edge 5 4
  | 41 => m.edge 5 5
  | 42 => m.edge 5 6
  | 43 => m.client 0 0
  | 44 => m.client 1 0
  | 45 => m.client 0 1
  | 46 => m.client 1 1
  | 47 => m.client 2 0
  | 48 => m.client 2 1
  | 49 => m.client 3 0
  | 50 => m.client 3 1
  | 51 => m.client 4 0
  | 52 => m.client 4 1
  | 53 => m.client 5 0
  | 54 => m.client 5 1
  | 55 => m.loc 0 0
  | 56 => m.loc 0 1
  | 57 => m.loc 0 2
  | 58 => m.loc 1 0
  | 59 => m.loc 1 1
  | 60 => m.loc 1 2
  | 61 => m.loc 2 0
  | 62 => m.loc 2 1
  | 63 => m.loc 2 2
  | 64 => m.loc 3 0
  | 65 => m.loc 3 1
  | 66 => m.loc 3 2
  | 67 => m.loc 4 0
  | 68 => m.loc 4 1
  | 69 => m.loc 4 2
  | _ => False
theorem rules0 (m : Model) (h : Rules m) : Input0 (value m) := by
  classical
  exact {
    c12 := h.square 0 1 2 3 (by decide) (by decide)
    c13 := h.square 0 1 2 4 (by decide) (by decide)
    c14 := h.square 0 1 2 5 (by decide) (by decide)
    c15 := h.square 0 1 2 6 (by decide) (by decide)
    c16 := h.square 0 1 3 4 (by decide) (by decide)
    c17 := h.square 0 1 3 5 (by decide) (by decide)
    c18 := h.square 0 1 3 6 (by decide) (by decide)
    c19 := h.square 0 1 4 5 (by decide) (by decide)
    c20 := h.square 0 1 4 6 (by decide) (by decide)
    c29 := h.square 0 2 1 3 (by decide) (by decide)
    c30 := h.square 0 2 1 4 (by decide) (by decide)
    c31 := h.square 0 2 1 5 (by decide) (by decide)
    c32 := h.square 0 2 1 6 (by decide) (by decide)
    c37 := h.square 0 2 3 4 (by decide) (by decide)
    c38 := h.square 0 2 3 5 (by decide) (by decide)
    c39 := h.square 0 2 3 6 (by decide) (by decide)
    c40 := h.square 0 2 4 5 (by decide) (by decide)
    c41 := h.square 0 2 4 6 (by decide) (by decide)
    c49 := h.square 0 3 1 2 (by decide) (by decide)
    c51 := h.square 0 3 1 4 (by decide) (by decide)
    c52 := h.square 0 3 1 5 (by decide) (by decide)
    c53 := h.square 0 3 1 6 (by decide) (by decide)
    c55 := h.square 0 3 2 4 (by decide) (by decide)
    c56 := h.square 0 3 2 5 (by decide) (by decide)
    c57 := h.square 0 3 2 6 (by decide) (by decide)
    c61 := h.square 0 3 4 5 (by decide) (by decide)
    c62 := h.square 0 3 4 6 (by decide) (by decide)
    c63 := h.square 0 3 5 6 (by decide) (by decide)
    c70 := h.square 0 4 1 2 (by decide) (by decide)
    c71 := h.square 0 4 1 3 (by decide) (by decide)
    c73 := h.square 0 4 1 5 (by decide) (by decide)
    c74 := h.square 0 4 1 6 (by decide) (by decide)
    c75 := h.square 0 4 2 3 (by decide) (by decide)
    c77 := h.square 0 4 2 5 (by decide) (by decide)
    c78 := h.square 0 4 2 6 (by decide) (by decide)
    c80 := h.square 0 4 3 5 (by decide) (by decide)
    c81 := h.square 0 4 3 6 (by decide) (by decide)
    c97 := h.square 0 5 2 4 (by decide) (by decide)
    c99 := h.square 0 5 2 6 (by decide) (by decide)
    c103 := h.square 0 5 4 5 (by decide) (by decide)
    c104 := h.square 0 5 4 6 (by decide) (by decide)
    c108 := h.square 1 2 0 3 (by decide) (by decide)
    c109 := h.square 1 2 0 4 (by decide) (by decide)
    c110 := h.square 1 2 0 5 (by decide) (by decide)
    c111 := h.square 1 2 0 6 (by decide) (by decide)
    c121 := h.square 1 2 3 4 (by decide) (by decide)
    c122 := h.square 1 2 3 5 (by decide) (by decide)
    c123 := h.square 1 2 3 6 (by decide) (by decide)
    c124 := h.square 1 2 4 5 (by decide) (by decide)
    c125 := h.square 1 2 4 6 (by decide) (by decide)
    c128 := h.square 1 3 0 2 (by decide) (by decide)
    c130 := h.square 1 3 0 4 (by decide) (by decide)
    c131 := h.square 1 3 0 5 (by decide) (by decide)
    c132 := h.square 1 3 0 6 (by decide) (by decide)
    c139 := h.square 1 3 2 4 (by decide) (by decide)
    c140 := h.square 1 3 2 5 (by decide) (by decide)
    c141 := h.square 1 3 2 6 (by decide) (by decide)
    c145 := h.square 1 3 4 5 (by decide) (by decide)
    c146 := h.square 1 3 4 6 (by decide) (by decide)
    c149 := h.square 1 4 0 2 (by decide) (by decide)
    c150 := h.square 1 4 0 3 (by decide) (by decide)
    c152 := h.square 1 4 0 5 (by decide) (by decide)
    c153 := h.square 1 4 0 6 (by decide) (by decide)
    c159 := h.square 1 4 2 3 (by decide) (by decide)
    c161 := h.square 1 4 2 5 (by decide) (by decide)
    c162 := h.square 1 4 2 6 (by decide) (by decide)
    c164 := h.square 1 4 3 5 (by decide) (by decide)
    c165 := h.square 1 4 3 6 (by decide) (by decide)
    c170 := h.square 1 5 0 2 (by decide) (by decide)
    c182 := h.square 1 5 2 5 (by decide) (by decide)
    c184 := h.square 1 5 3 4 (by decide) (by decide)
    c185 := h.square 1 5 3 5 (by decide) (by decide)
    c190 := h.square 2 3 0 1 (by decide) (by decide)
    c193 := h.square 2 3 0 4 (by decide) (by decide)
    c194 := h.square 2 3 0 5 (by decide) (by decide)
    c195 := h.square 2 3 0 6 (by decide) (by decide)
    c198 := h.square 2 3 1 4 (by decide) (by decide)
    c199 := h.square 2 3 1 5 (by decide) (by decide)
    c200 := h.square 2 3 1 6 (by decide) (by decide)
    c208 := h.square 2 3 4 5 (by decide) (by decide)
  }
theorem rules1 (m : Model) (h : Rules m) : Input1 (value m) := by
  classical
  exact {
    c209 := h.square 2 3 4 6 (by decide) (by decide)
    c211 := h.square 2 4 0 1 (by decide) (by decide)
    c213 := h.square 2 4 0 3 (by decide) (by decide)
    c215 := h.square 2 4 0 5 (by decide) (by decide)
    c216 := h.square 2 4 0 6 (by decide) (by decide)
    c218 := h.square 2 4 1 3 (by decide) (by decide)
    c220 := h.square 2 4 1 5 (by decide) (by decide)
    c221 := h.square 2 4 1 6 (by decide) (by decide)
    c227 := h.square 2 4 3 5 (by decide) (by decide)
    c228 := h.square 2 4 3 6 (by decide) (by decide)
    c250 := h.square 2 5 4 5 (by decide) (by decide)
    c251 := h.square 2 5 4 6 (by decide) (by decide)
    c253 := h.square 3 4 0 1 (by decide) (by decide)
    c254 := h.square 3 4 0 2 (by decide) (by decide)
    c257 := h.square 3 4 0 5 (by decide) (by decide)
    c258 := h.square 3 4 0 6 (by decide) (by decide)
    c259 := h.square 3 4 1 2 (by decide) (by decide)
    c262 := h.square 3 4 1 5 (by decide) (by decide)
    c263 := h.square 3 4 1 6 (by decide) (by decide)
    c266 := h.square 3 4 2 5 (by decide) (by decide)
    c267 := h.square 3 4 2 6 (by decide) (by decide)
    c279 := h.square 3 5 0 6 (by decide) (by decide)
    c283 := h.square 3 5 1 5 (by decide) (by decide)
    c296 := h.square 4 5 0 2 (by decide) (by decide)
    c299 := h.square 4 5 0 5 (by decide) (by decide)
    c301 := h.square 4 5 1 2 (by decide) (by decide)
    c306 := h.square 4 5 2 3 (by decide) (by decide)
    c309 := h.square 4 5 2 6 (by decide) (by decide)
    c316 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c317 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c318 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c319 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c320 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c321 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c322 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c323 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c324 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c325 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c326 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c327 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c328 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c331 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c332 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c333 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c334 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c335 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c336 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c337 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c338 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c339 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c340 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c341 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c342 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c343 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c344 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c345 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c346 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c348 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c350 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c352 := (h.supply 5 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c358 := (h.supply 5 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c361 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c362 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c363 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c364 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c366 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c367 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c368 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c369 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c370 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c371 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c372 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c373 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c375 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c376 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c377 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c378 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c379 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c380 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c381 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  }
theorem rules2 (m : Model) (h : Rules m) : Input2 (value m) := by
  classical
  exact {
    c382 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c383 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c384 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c385 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c386 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c388 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c389 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c390 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c391 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c393 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c394 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c395 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c397 := (h.supply 5 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c406 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c407 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c408 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c409 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c412 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c414 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c415 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c416 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c418 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c419 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c420 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c421 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c424 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c425 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c426 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c427 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c428 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c430 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c431 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c432 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c433 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c434 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c435 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c436 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c437 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c438 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c439 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c440 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c442 := (h.supply 5 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c448 := (h.supply 5 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c450 := (h.supply 5 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c451 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c452 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c453 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c454 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c456 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c457 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c459 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c460 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c461 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c462 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c463 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c464 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c465 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c466 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c467 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c468 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c469 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c470 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c471 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c472 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c473 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c474 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c475 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c476 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c477 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c479 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c480 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c481 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c482 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c483 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c484 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c485 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c487 := (h.supply 5 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c489 := (h.supply 5 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c493 := (h.supply 5 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c495 := (h.supply 5 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  }
theorem rules3 (m : Model) (h : Rules m) : Input3 (value m) := by
  classical
  exact {
    c496 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
    c497 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c498 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c499 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c500 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c501 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c502 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c503 := (h.supply 0 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c506 := (h.supply 1 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c507 := (h.supply 1 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c508 := (h.supply 1 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c509 := (h.supply 1 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c510 := (h.supply 1 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c512 := (h.supply 1 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c513 := (h.supply 1 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c515 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c516 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c517 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c518 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c519 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c520 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c521 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c522 := (h.supply 2 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c524 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c525 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c526 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
    c527 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
    c528 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
    c529 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
    c530 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
    c531 := (h.supply 3 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c540 := (h.supply 5 4 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
    c541 := h.someLoc 0
    c542 := if a : m.loc 0 2 then Or.inr (h.pureLoc 0 1 (by decide) a) else Or.inl a
    c543 := if a : m.loc 0 0 then (if b : m.client 1 0 then Or.inr (Or.inr (h.otherLoc 0 1 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c544 := if a : m.loc 0 1 then (if b : m.client 1 1 then Or.inr (Or.inr (h.otherLoc 0 1 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c545 := if a : m.loc 0 2 then Or.inr (h.pureLoc 0 2 (by decide) a) else Or.inl a
    c546 := if a : m.loc 0 0 then (if b : m.client 2 0 then Or.inr (Or.inr (h.otherLoc 0 2 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c547 := if a : m.loc 0 1 then (if b : m.client 2 1 then Or.inr (Or.inr (h.otherLoc 0 2 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c548 := if a : m.loc 0 2 then Or.inr (h.pureLoc 0 3 (by decide) a) else Or.inl a
    c549 := if a : m.loc 0 0 then (if b : m.client 3 0 then Or.inr (Or.inr (h.otherLoc 0 3 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c550 := if a : m.loc 0 1 then (if b : m.client 3 1 then Or.inr (Or.inr (h.otherLoc 0 3 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c551 := if a : m.loc 0 2 then Or.inr (h.pureLoc 0 4 (by decide) a) else Or.inl a
    c552 := if a : m.loc 0 0 then (if b : m.client 4 0 then Or.inr (Or.inr (h.otherLoc 0 4 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c553 := if a : m.loc 0 1 then (if b : m.client 4 1 then Or.inr (Or.inr (h.otherLoc 0 4 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c557 := if a : m.loc 0 0 then Or.inr (h.useLoc 0 0 a) else Or.inl a
    c558 := if a : m.loc 0 1 then Or.inr (h.useLoc 0 1 a) else Or.inl a
    c559 := h.someLoc 1
    c560 := if a : m.loc 1 2 then Or.inr (h.pureLoc 1 0 (by decide) a) else Or.inl a
    c561 := if a : m.loc 1 0 then (if b : m.client 0 0 then Or.inr (Or.inr (h.otherLoc 1 0 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c562 := if a : m.loc 1 1 then (if b : m.client 0 1 then Or.inr (Or.inr (h.otherLoc 1 0 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c563 := if a : m.loc 1 2 then Or.inr (h.pureLoc 1 2 (by decide) a) else Or.inl a
    c564 := if a : m.loc 1 0 then (if b : m.client 2 0 then Or.inr (Or.inr (h.otherLoc 1 2 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c565 := if a : m.loc 1 1 then (if b : m.client 2 1 then Or.inr (Or.inr (h.otherLoc 1 2 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c566 := if a : m.loc 1 2 then Or.inr (h.pureLoc 1 3 (by decide) a) else Or.inl a
    c567 := if a : m.loc 1 0 then (if b : m.client 3 0 then Or.inr (Or.inr (h.otherLoc 1 3 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c568 := if a : m.loc 1 1 then (if b : m.client 3 1 then Or.inr (Or.inr (h.otherLoc 1 3 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c569 := if a : m.loc 1 2 then Or.inr (h.pureLoc 1 4 (by decide) a) else Or.inl a
    c570 := if a : m.loc 1 0 then (if b : m.client 4 0 then Or.inr (Or.inr (h.otherLoc 1 4 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c571 := if a : m.loc 1 1 then (if b : m.client 4 1 then Or.inr (Or.inr (h.otherLoc 1 4 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c575 := if a : m.loc 1 0 then Or.inr (h.useLoc 1 0 a) else Or.inl a
    c576 := if a : m.loc 1 1 then Or.inr (h.useLoc 1 1 a) else Or.inl a
    c577 := h.someLoc 2
    c578 := if a : m.loc 2 2 then Or.inr (h.pureLoc 2 0 (by decide) a) else Or.inl a
    c579 := if a : m.loc 2 0 then (if b : m.client 0 0 then Or.inr (Or.inr (h.otherLoc 2 0 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c580 := if a : m.loc 2 1 then (if b : m.client 0 1 then Or.inr (Or.inr (h.otherLoc 2 0 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c581 := if a : m.loc 2 2 then Or.inr (h.pureLoc 2 1 (by decide) a) else Or.inl a
    c582 := if a : m.loc 2 0 then (if b : m.client 1 0 then Or.inr (Or.inr (h.otherLoc 2 1 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c583 := if a : m.loc 2 1 then (if b : m.client 1 1 then Or.inr (Or.inr (h.otherLoc 2 1 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c584 := if a : m.loc 2 2 then Or.inr (h.pureLoc 2 3 (by decide) a) else Or.inl a
    c585 := if a : m.loc 2 0 then (if b : m.client 3 0 then Or.inr (Or.inr (h.otherLoc 2 3 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c586 := if a : m.loc 2 1 then (if b : m.client 3 1 then Or.inr (Or.inr (h.otherLoc 2 3 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c587 := if a : m.loc 2 2 then Or.inr (h.pureLoc 2 4 (by decide) a) else Or.inl a
    c588 := if a : m.loc 2 0 then (if b : m.client 4 0 then Or.inr (Or.inr (h.otherLoc 2 4 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c589 := if a : m.loc 2 1 then (if b : m.client 4 1 then Or.inr (Or.inr (h.otherLoc 2 4 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c593 := if a : m.loc 2 0 then Or.inr (h.useLoc 2 0 a) else Or.inl a
    c595 := h.someLoc 3
    c596 := if a : m.loc 3 2 then Or.inr (h.pureLoc 3 0 (by decide) a) else Or.inl a
    c597 := if a : m.loc 3 0 then (if b : m.client 0 0 then Or.inr (Or.inr (h.otherLoc 3 0 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c598 := if a : m.loc 3 1 then (if b : m.client 0 1 then Or.inr (Or.inr (h.otherLoc 3 0 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
  }
theorem rules4 (m : Model) (h : Rules m) : Input4 (value m) := by
  classical
  exact {
    c599 := if a : m.loc 3 2 then Or.inr (h.pureLoc 3 1 (by decide) a) else Or.inl a
    c600 := if a : m.loc 3 0 then (if b : m.client 1 0 then Or.inr (Or.inr (h.otherLoc 3 1 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c601 := if a : m.loc 3 1 then (if b : m.client 1 1 then Or.inr (Or.inr (h.otherLoc 3 1 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c602 := if a : m.loc 3 2 then Or.inr (h.pureLoc 3 2 (by decide) a) else Or.inl a
    c603 := if a : m.loc 3 0 then (if b : m.client 2 0 then Or.inr (Or.inr (h.otherLoc 3 2 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c604 := if a : m.loc 3 1 then (if b : m.client 2 1 then Or.inr (Or.inr (h.otherLoc 3 2 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c605 := if a : m.loc 3 2 then Or.inr (h.pureLoc 3 4 (by decide) a) else Or.inl a
    c606 := if a : m.loc 3 0 then (if b : m.client 4 0 then Or.inr (Or.inr (h.otherLoc 3 4 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c607 := if a : m.loc 3 1 then (if b : m.client 4 1 then Or.inr (Or.inr (h.otherLoc 3 4 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c613 := h.someLoc 4
    c614 := if a : m.loc 4 2 then Or.inr (h.pureLoc 4 0 (by decide) a) else Or.inl a
    c615 := if a : m.loc 4 0 then (if b : m.client 0 0 then Or.inr (Or.inr (h.otherLoc 4 0 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c616 := if a : m.loc 4 1 then (if b : m.client 0 1 then Or.inr (Or.inr (h.otherLoc 4 0 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c617 := if a : m.loc 4 2 then Or.inr (h.pureLoc 4 1 (by decide) a) else Or.inl a
    c618 := if a : m.loc 4 0 then (if b : m.client 1 0 then Or.inr (Or.inr (h.otherLoc 4 1 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c619 := if a : m.loc 4 1 then (if b : m.client 1 1 then Or.inr (Or.inr (h.otherLoc 4 1 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c620 := if a : m.loc 4 2 then Or.inr (h.pureLoc 4 2 (by decide) a) else Or.inl a
    c621 := if a : m.loc 4 0 then (if b : m.client 2 0 then Or.inr (Or.inr (h.otherLoc 4 2 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c622 := if a : m.loc 4 1 then (if b : m.client 2 1 then Or.inr (Or.inr (h.otherLoc 4 2 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c623 := if a : m.loc 4 2 then Or.inr (h.pureLoc 4 3 (by decide) a) else Or.inl a
    c624 := if a : m.loc 4 0 then (if b : m.client 3 0 then Or.inr (Or.inr (h.otherLoc 4 3 0 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c625 := if a : m.loc 4 1 then (if b : m.client 3 1 then Or.inr (Or.inr (h.otherLoc 4 3 1 (by decide) a b)) else Or.inr (Or.inl b)) else Or.inl a
    c626 := if a : m.loc 4 2 then Or.inr (h.pureLoc 4 5 (by decide) a) else Or.inl a
    c629 := if a : m.loc 4 0 then Or.inr (h.useLoc 4 0 a) else Or.inl a
    c630 := if a : m.loc 4 1 then Or.inr (h.useLoc 4 1 a) else Or.inl a
  }
theorem noModel (m : Model) (h : Rules m) : False :=
  propositionalConflict (value m) ⟨rules0 m h, rules1 m h, rules2 m h, rules3 m h, rules4 m h⟩
end Cached8101.FiveSixSeven
#print axioms Cached8101.FiveSixSeven.noModel
