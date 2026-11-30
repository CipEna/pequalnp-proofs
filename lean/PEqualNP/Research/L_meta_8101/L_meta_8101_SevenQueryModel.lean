import PEqualNP.Defs

namespace Cached8101.SevenCore

structure Model where
  edge : Fin 7 → Fin 7 → Prop
  pc : Fin 3 → Fin 7 → Prop
  lc : Fin 3 → Fin 7 → Prop

def first (p : Fin 4) : Fin 7 := p.castLE (by decide)
def last (r : Fin 3) : Fin 7 := ⟨4+r.val,by omega⟩

def Model.inc (m : Model) (d : Bool) (p l : Fin 7) : Prop :=
  if d then m.edge l p else m.edge p l

def Model.client (m : Model) (d : Bool) (r : Fin 3) (p : Fin 7) : Prop :=
  if d then m.lc r p else m.pc r p

def via (m : Model) (d : Bool) (t p : Fin 7) (r : Fin 3) : Prop :=
  m.client d r p ∧ ¬m.client d r t ∧ m.inc d t (last r)

def own (m : Model) (d : Bool) (t p : Fin 7) : Prop :=
  if h : p.val < 4 then m.inc d t p else
    ∀ y, m.client (!d) ⟨p.val-4,by omega⟩ y → m.inc d t y

structure QueryConditions (m : Model) : Prop where
  square : ∀ p q l b, p ≠ q → l ≠ b → m.edge p l → m.edge q l → m.edge p b → m.edge q b → False
  supply : ∀ d t p, t ≠ p → own m d t p ∨ ∃ r, via m d t p r

theorem viaList {m : Model} {d : Bool} {t p : Fin 7} (h : ∃ r, via m d t p r) :
    via m d t p 0 ∨ via m d t p 1 ∨ via m d t p 2 := by
  obtain ⟨r,hr⟩ := h
  fin_cases r
  · exact Or.inl hr
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hr)

theorem tagRule {m : Model} (h : QueryConditions m) (d : Bool) (t : Fin 7) (a : Fin 4)
    (ne : t ≠ first a) :
    m.inc d t (first a) ∨ via m d t (first a) 0 ∨ via m d t (first a) 1 ∨ via m d t (first a) 2 := by
  rcases h.supply d t (first a) ne with o|v
  · exact Or.inl (by simpa [own,first,a.isLt] using o)
  · exact Or.inr (viaList v)

theorem extraRule {m : Model} (h : QueryConditions m) (d : Bool) (t : Fin 7) (r : Fin 3) (y : Fin 7)
    (ne : t ≠ last r) :
    ¬m.client (!d) r y ∨ m.inc d t y ∨
      via m d t (last r) 0 ∨ via m d t (last r) 1 ∨ via m d t (last r) 2 := by
  classical
  rcases h.supply d t (last r) ne with o|v
  · by_cases e : m.client (!d) r y
    · exact Or.inr (Or.inl ((by simpa [own,last] using o : ∀ v, m.client (!d) r v → m.inc d t v) y e))
    · exact Or.inl e
  · exact Or.inr (Or.inr (viaList v))

theorem squareRule {m : Model} (h : QueryConditions m) (p q l b : Fin 7)
    (pq : p ≠ q) (lb : l ≠ b) : ¬m.edge p l ∨ ¬m.edge q l ∨ ¬m.edge p b ∨ ¬m.edge q b := by
  classical
  have z := h.square p q l b pq lb
  tauto

-- The twelve possible patterns comprise four paired owners, three additional
-- owners of either color and the two pure operands. The model allows all of
-- them to be selected independently.
def side (m : Model) (s : Fin 12) (d : Bool) (v : Fin 7) : Prop :=
  match s.val with
  | 0 => v.val = 0
  | 1 => v.val = 1
  | 2 => v.val = 2
  | 3 => v.val = 3
  | 4 => if d then m.lc 0 v else v.val = 4
  | 5 => if d then m.lc 1 v else v.val = 5
  | 6 => if d then m.lc 2 v else v.val = 6
  | 7 => if d then v.val = 4 else m.pc 0 v
  | 8 => if d then v.val = 5 else m.pc 1 v
  | 9 => if d then v.val = 6 else m.pc 2 v
  | 10 => d = false
  | _ => d = true

def inside (m : Model) (c : Bool) (t : Fin 7) (d : Bool) (v : Fin 7) : Prop :=
  if c = d then v ≠ t else m.inc c t v

end Cached8101.SevenCore
