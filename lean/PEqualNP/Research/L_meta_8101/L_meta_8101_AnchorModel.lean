import PEqualNP.Research.L_meta_8101.L_meta_8101_AnchorRup01
namespace Cached8101.SixAnchor

structure Model where
  edge : Fin 7 → Fin 6 → Prop
  client : Fin 7 → Fin 2 → Prop

def ptag (p : Fin 4) : Fin 7 := p.castLE (by decide)
def ltag (p : Fin 4) : Fin 6 := p.castLE (by decide)
def extra (r : Fin 2) : Fin 6 := ⟨4+r.val,by omega⟩

def backupHit (m : Model) (t : Fin 7) (p : Fin 4) (r : Fin 2) : Prop :=
  m.client (ptag p) r ∧ ¬m.client t r ∧ m.edge t (extra r)

structure Conditions (m : Model) : Prop where
  square : ∀ p q l b, p ≠ q → l ≠ b →
    ¬m.edge p l ∨ ¬m.edge p b ∨ ¬m.edge q l ∨ ¬m.edge q b
  supply : ∀ t p, t ≠ ptag p → m.edge t (ltag p) ∨ backupHit m t p 0 ∨ backupHit m t p 1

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
  | 13 => m.edge 2 0
  | 14 => m.edge 2 1
  | 15 => m.edge 2 2
  | 16 => m.edge 2 3
  | 17 => m.edge 2 4
  | 18 => m.edge 2 5
  | 19 => m.edge 3 0
  | 20 => m.edge 3 1
  | 21 => m.edge 3 2
  | 22 => m.edge 3 3
  | 23 => m.edge 3 4
  | 24 => m.edge 3 5
  | 25 => m.edge 4 0
  | 26 => m.edge 4 1
  | 27 => m.edge 4 2
  | 28 => m.edge 4 3
  | 29 => m.edge 4 4
  | 30 => m.edge 4 5
  | 31 => m.edge 5 0
  | 32 => m.edge 5 1
  | 33 => m.edge 5 2
  | 34 => m.edge 5 3
  | 35 => m.edge 5 4
  | 36 => m.edge 5 5
  | 37 => m.edge 6 0
  | 38 => m.edge 6 1
  | 39 => m.edge 6 2
  | 40 => m.edge 6 3
  | 41 => m.edge 6 4
  | 42 => m.edge 6 5
  | 43 => m.client 1 0
  | 44 => m.client 0 0
  | 45 => m.client 1 1
  | 46 => m.client 0 1
  | 47 => m.client 2 0
  | 48 => m.client 2 1
  | 49 => m.client 3 0
  | 50 => m.client 3 1
  | 51 => m.client 4 0
  | 52 => m.client 4 1
  | 53 => m.client 5 0
  | 54 => m.client 5 1
  | 55 => m.client 6 0
  | 56 => m.client 6 1
  | _ => False
theorem rules0 (m : Model) (h : Conditions m) : Input0 (value m) := {
  c10 := h.square 0 1 2 3 (by decide) (by decide)
  c11 := h.square 0 1 2 4 (by decide) (by decide)
  c22 := h.square 0 2 1 3 (by decide) (by decide)
  c36 := h.square 0 3 1 2 (by decide) (by decide)
  c41 := h.square 0 3 2 4 (by decide) (by decide)
  c42 := h.square 0 3 2 5 (by decide) (by decide)
  c51 := h.square 0 4 1 2 (by decide) (by decide)
  c52 := h.square 0 4 1 3 (by decide) (by decide)
  c53 := h.square 0 4 1 4 (by decide) (by decide)
  c54 := h.square 0 4 1 5 (by decide) (by decide)
  c55 := h.square 0 4 2 3 (by decide) (by decide)
  c56 := h.square 0 4 2 4 (by decide) (by decide)
  c58 := h.square 0 4 3 4 (by decide) (by decide)
  c66 := h.square 0 5 1 2 (by decide) (by decide)
  c67 := h.square 0 5 1 3 (by decide) (by decide)
  c68 := h.square 0 5 1 4 (by decide) (by decide)
  c70 := h.square 0 5 2 3 (by decide) (by decide)
  c71 := h.square 0 5 2 4 (by decide) (by decide)
  c72 := h.square 0 5 2 5 (by decide) (by decide)
  c81 := h.square 0 6 1 2 (by decide) (by decide)
  c82 := h.square 0 6 1 3 (by decide) (by decide)
  c83 := h.square 0 6 1 4 (by decide) (by decide)
  c84 := h.square 0 6 1 5 (by decide) (by decide)
  c85 := h.square 0 6 2 3 (by decide) (by decide)
  c86 := h.square 0 6 2 4 (by decide) (by decide)
  c87 := h.square 0 6 2 5 (by decide) (by decide)
  c88 := h.square 0 6 3 4 (by decide) (by decide)
  c89 := h.square 0 6 3 5 (by decide) (by decide)
  c93 := h.square 1 2 0 3 (by decide) (by decide)
  c104 := h.square 1 2 3 5 (by decide) (by decide)
  c107 := h.square 1 3 0 2 (by decide) (by decide)
  c116 := h.square 1 3 2 4 (by decide) (by decide)
  c122 := h.square 1 4 0 2 (by decide) (by decide)
  c123 := h.square 1 4 0 3 (by decide) (by decide)
  c124 := h.square 1 4 0 4 (by decide) (by decide)
  c130 := h.square 1 4 2 3 (by decide) (by decide)
  c132 := h.square 1 4 2 5 (by decide) (by decide)
  c133 := h.square 1 4 3 4 (by decide) (by decide)
  c134 := h.square 1 4 3 5 (by decide) (by decide)
  c137 := h.square 1 5 0 2 (by decide) (by decide)
  c138 := h.square 1 5 0 3 (by decide) (by decide)
  c139 := h.square 1 5 0 4 (by decide) (by decide)
  c140 := h.square 1 5 0 5 (by decide) (by decide)
  c145 := h.square 1 5 2 3 (by decide) (by decide)
  c152 := h.square 1 6 0 2 (by decide) (by decide)
  c153 := h.square 1 6 0 3 (by decide) (by decide)
  c155 := h.square 1 6 0 5 (by decide) (by decide)
  c160 := h.square 1 6 2 3 (by decide) (by decide)
  c161 := h.square 1 6 2 4 (by decide) (by decide)
  c163 := h.square 1 6 3 4 (by decide) (by decide)
  c164 := h.square 1 6 3 5 (by decide) (by decide)
  c166 := h.square 2 3 0 1 (by decide) (by decide)
  c173 := h.square 2 3 1 4 (by decide) (by decide)
  c181 := h.square 2 4 0 1 (by decide) (by decide)
  c183 := h.square 2 4 0 3 (by decide) (by decide)
  c184 := h.square 2 4 0 4 (by decide) (by decide)
  c187 := h.square 2 4 1 3 (by decide) (by decide)
  c188 := h.square 2 4 1 4 (by decide) (by decide)
  c189 := h.square 2 4 1 5 (by decide) (by decide)
  c194 := h.square 2 4 3 5 (by decide) (by decide)
  c196 := h.square 2 5 0 1 (by decide) (by decide)
  c198 := h.square 2 5 0 3 (by decide) (by decide)
  c199 := h.square 2 5 0 4 (by decide) (by decide)
  c200 := h.square 2 5 0 5 (by decide) (by decide)
  c202 := h.square 2 5 1 3 (by decide) (by decide)
  c203 := h.square 2 5 1 4 (by decide) (by decide)
  c204 := h.square 2 5 1 5 (by decide) (by decide)
  c208 := h.square 2 5 3 4 (by decide) (by decide)
  c209 := h.square 2 5 3 5 (by decide) (by decide)
  c211 := h.square 2 6 0 1 (by decide) (by decide)
  c213 := h.square 2 6 0 3 (by decide) (by decide)
  c215 := h.square 2 6 0 5 (by decide) (by decide)
  c217 := h.square 2 6 1 3 (by decide) (by decide)
  c218 := h.square 2 6 1 4 (by decide) (by decide)
  c219 := h.square 2 6 1 5 (by decide) (by decide)
  c224 := h.square 2 6 3 5 (by decide) (by decide)
  c226 := h.square 3 4 0 1 (by decide) (by decide)
  c227 := h.square 3 4 0 2 (by decide) (by decide)
  c229 := h.square 3 4 0 4 (by decide) (by decide)
  c231 := h.square 3 4 1 2 (by decide) (by decide)
}
theorem rules1 (m : Model) (h : Conditions m) : Input1 (value m) := {
  c233 := h.square 3 4 1 4 (by decide) (by decide)
  c236 := h.square 3 4 2 4 (by decide) (by decide)
  c241 := h.square 3 5 0 1 (by decide) (by decide)
  c242 := h.square 3 5 0 2 (by decide) (by decide)
  c244 := h.square 3 5 0 4 (by decide) (by decide)
  c245 := h.square 3 5 0 5 (by decide) (by decide)
  c246 := h.square 3 5 1 2 (by decide) (by decide)
  c248 := h.square 3 5 1 4 (by decide) (by decide)
  c251 := h.square 3 5 2 4 (by decide) (by decide)
  c252 := h.square 3 5 2 5 (by decide) (by decide)
  c256 := h.square 3 6 0 1 (by decide) (by decide)
  c257 := h.square 3 6 0 2 (by decide) (by decide)
  c259 := h.square 3 6 0 4 (by decide) (by decide)
  c260 := h.square 3 6 0 5 (by decide) (by decide)
  c261 := h.square 3 6 1 2 (by decide) (by decide)
  c263 := h.square 3 6 1 4 (by decide) (by decide)
  c266 := h.square 3 6 2 4 (by decide) (by decide)
  c267 := h.square 3 6 2 5 (by decide) (by decide)
  c270 := h.square 3 6 4 5 (by decide) (by decide)
  c271 := h.square 4 5 0 1 (by decide) (by decide)
  c272 := h.square 4 5 0 2 (by decide) (by decide)
  c273 := h.square 4 5 0 3 (by decide) (by decide)
  c274 := h.square 4 5 0 4 (by decide) (by decide)
  c275 := h.square 4 5 0 5 (by decide) (by decide)
  c276 := h.square 4 5 1 2 (by decide) (by decide)
  c277 := h.square 4 5 1 3 (by decide) (by decide)
  c278 := h.square 4 5 1 4 (by decide) (by decide)
  c279 := h.square 4 5 1 5 (by decide) (by decide)
  c280 := h.square 4 5 2 3 (by decide) (by decide)
  c281 := h.square 4 5 2 4 (by decide) (by decide)
  c282 := h.square 4 5 2 5 (by decide) (by decide)
  c283 := h.square 4 5 3 4 (by decide) (by decide)
  c284 := h.square 4 5 3 5 (by decide) (by decide)
  c285 := h.square 4 5 4 5 (by decide) (by decide)
  c286 := h.square 4 6 0 1 (by decide) (by decide)
  c287 := h.square 4 6 0 2 (by decide) (by decide)
  c288 := h.square 4 6 0 3 (by decide) (by decide)
  c289 := h.square 4 6 0 4 (by decide) (by decide)
  c290 := h.square 4 6 0 5 (by decide) (by decide)
  c291 := h.square 4 6 1 2 (by decide) (by decide)
  c292 := h.square 4 6 1 3 (by decide) (by decide)
  c293 := h.square 4 6 1 4 (by decide) (by decide)
  c294 := h.square 4 6 1 5 (by decide) (by decide)
  c295 := h.square 4 6 2 3 (by decide) (by decide)
  c296 := h.square 4 6 2 4 (by decide) (by decide)
  c297 := h.square 4 6 2 5 (by decide) (by decide)
  c298 := h.square 4 6 3 4 (by decide) (by decide)
  c299 := h.square 4 6 3 5 (by decide) (by decide)
  c300 := h.square 4 6 4 5 (by decide) (by decide)
  c301 := h.square 5 6 0 1 (by decide) (by decide)
  c302 := h.square 5 6 0 2 (by decide) (by decide)
  c303 := h.square 5 6 0 3 (by decide) (by decide)
  c304 := h.square 5 6 0 4 (by decide) (by decide)
  c305 := h.square 5 6 0 5 (by decide) (by decide)
  c307 := h.square 5 6 1 3 (by decide) (by decide)
  c308 := h.square 5 6 1 4 (by decide) (by decide)
  c309 := h.square 5 6 1 5 (by decide) (by decide)
  c310 := h.square 5 6 2 3 (by decide) (by decide)
  c311 := h.square 5 6 2 4 (by decide) (by decide)
  c312 := h.square 5 6 2 5 (by decide) (by decide)
  c313 := h.square 5 6 3 4 (by decide) (by decide)
  c314 := h.square 5 6 3 5 (by decide) (by decide)
  c315 := h.square 5 6 4 5 (by decide) (by decide)
  c317 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c318 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c319 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c320 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c321 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c323 := (h.supply 0 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c326 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c327 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c328 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c329 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c330 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c332 := (h.supply 0 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c335 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c336 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c337 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c338 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c339 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
}
theorem rules2 (m : Model) (h : Conditions m) : Input2 (value m) := {
  c340 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c341 := (h.supply 0 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c344 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c346 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c347 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c348 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c349 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c350 := (h.supply 1 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c353 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c354 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c355 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c356 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c357 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c359 := (h.supply 1 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c361 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c362 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c363 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c364 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c365 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c366 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c368 := (h.supply 1 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c371 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c373 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c374 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c375 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c376 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c377 := (h.supply 2 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c380 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c381 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c382 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c383 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c384 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c386 := (h.supply 2 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c388 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c389 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c390 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c391 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c392 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c393 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c394 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c395 := (h.supply 2 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c398 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c399 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c400 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c401 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c402 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c403 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c404 := (h.supply 3 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c406 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c407 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c408 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c409 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c410 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c413 := (h.supply 3 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c415 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c416 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c417 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c418 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.1)))
  c419 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.1)) (fun z => Or.inr (Or.inr z.2.1)))
  c421 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c422 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.1)))
  c423 := (h.supply 3 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c424 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c426 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c430 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c432 := (h.supply 4 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c433 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c435 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c439 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c441 := (h.supply 4 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c442 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c444 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c448 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c450 := (h.supply 4 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c451 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c453 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c457 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c459 := (h.supply 4 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c460 := (h.supply 5 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c462 := (h.supply 5 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
}
theorem rules3 (m : Model) (h : Conditions m) : Input3 (value m) := {
  c466 := (h.supply 5 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c468 := (h.supply 5 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c469 := (h.supply 5 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c471 := (h.supply 5 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c475 := (h.supply 5 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c477 := (h.supply 5 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c478 := (h.supply 5 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c480 := (h.supply 5 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c484 := (h.supply 5 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c486 := (h.supply 5 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c489 := (h.supply 5 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c493 := (h.supply 5 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c495 := (h.supply 5 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c496 := (h.supply 6 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c498 := (h.supply 6 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c502 := (h.supply 6 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c504 := (h.supply 6 0 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c505 := (h.supply 6 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c507 := (h.supply 6 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c511 := (h.supply 6 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c513 := (h.supply 6 1 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c514 := (h.supply 6 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c516 := (h.supply 6 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c520 := (h.supply 6 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c522 := (h.supply 6 2 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
  c523 := (h.supply 6 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.1)))
  c525 := (h.supply 6 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.1)) (fun z => Or.inr (Or.inr z.2.2)))
  c529 := (h.supply 6 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.1)))
  c531 := (h.supply 6 3 (by decide)).elim Or.inl (fun alt => alt.elim (fun z => Or.inr (Or.inl z.2.2)) (fun z => Or.inr (Or.inr z.2.2)))
}
theorem noModel (m : Model) (h : Conditions m) : False := by
  apply propositionalConflict (value m)
  exact ⟨rules0 m h, rules1 m h, rules2 m h, rules3 m h⟩
end Cached8101.SixAnchor
#print axioms Cached8101.SixAnchor.noModel
