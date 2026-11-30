import PEqualNP.Research.L_meta_8101.L_meta_8101_EightOrder
namespace Cached8101.EightSquare

def tag (a : Fin 4) : Fin 8 := Fin.castAdd 4 a
def extra (a : Fin 4) : Fin 8 := Fin.natAdd 4 a

structure Model where
  edge : Fin 8 → Fin 8 → Prop
  client : Bool → Fin 8 → Fin 4 → Prop

def inc (m : Model) (d : Bool) (p y : Fin 8) := if d then m.edge y p else m.edge p y

def via (m : Model) (d : Bool) (t : Fin 8) (a r : Fin 4) :=
  m.client d (tag a) r ∧ ¬m.client d t r ∧ inc m d t (extra r)

def good (m : Model) (d : Bool) (p y : Fin 8) (r : Fin 4) :=
  m.client d p r ∧ extra r ≠ y ∧ ∀ t, t ≠ p → m.client d t r → inc m d t y

structure Rules (m : Model) : Prop where
  square : ∀ p q a b, p ≠ q → a ≠ b →
    ¬m.edge p a ∨ ¬m.edge p b ∨ ¬m.edge q a ∨ ¬m.edge q b
  incoming : ∀ d t, ∃ r, m.client d t r
  supply : ∀ d t a, t ≠ tag a → inc m d t (tag a) ∨ ∃ r, via m d t a r
  tagged : ∀ d a, ∃ r, good m d (tag a) (tag a) r
  untagged : ∀ d i y, m.client (!d) y i → ∃ r, good m d (extra i) y r

structure Ordered (m : Model) (pick : Bool → Fin 4 → Fin 4) : Prop where
  rules : Rules m
  chosen : ∀ d a, good m d (tag a) (tag a) (pick d a)
  previous : ∀ d p (r : Fin 3), (pick d p).val = r.val+1 →
    ∃ t, t < p ∧ (pick d t).val = r.val

theorem fourList {p : Fin 4 → Prop} (h : ∃ r,p r) : p 0 ∨ p 1 ∨ p 2 ∨ p 3 := by
  obtain ⟨r,hr⟩ := h
  fin_cases r <;> tauto

def extend {n} (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (4+n)) :=
  finSumFinEquiv.symm.trans ((a.sumCongr b).trans finSumFinEquiv)

theorem extendLeft {n} (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin n)) (i : Fin 4) :
    extend a b (Fin.castAdd n i) = Fin.castAdd n (a i) := by
  simp [extend,finSumFinEquiv_symm_apply_castAdd]

theorem extendRight {n} (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin n)) (r : Fin n) :
    extend a b (Fin.natAdd 4 r) = Fin.natAdd 4 (b r) := by
  simp [extend,finSumFinEquiv_symm_apply_natAdd]

def shift (b : Equiv.Perm (Fin 4)) := extend (Equiv.refl (Fin 4)) b
@[simp] theorem shiftTag (b : Equiv.Perm (Fin 4)) (p : Fin 4) : shift b (tag p) = tag p := extendLeft ..
@[simp] theorem shiftExtra (b : Equiv.Perm (Fin 4)) (r : Fin 4) : shift b (extra r) = extra (b r) := extendRight ..

def pull (m : Model) (b : Bool → Equiv.Perm (Fin 4)) : Model :=
  ⟨fun p l => m.edge (shift (b true) p) (shift (b false) l),
   fun d p r => m.client d (shift (b (!d)) p) (b d r)⟩

@[simp] theorem pullInc (m : Model) (b : Bool → Equiv.Perm (Fin 4)) (d : Bool) (p l : Fin 8) :
    inc (pull m b) d p l ↔ inc m d (shift (b (!d)) p) (shift (b d) l) := by cases d <;> rfl

theorem pullGood {m : Model} {b : Bool → Equiv.Perm (Fin 4)} {d p y r}
    (h : good m d (shift (b (!d)) p) (shift (b d) y) (b d r)) : good (pull m b) d p y r := by
  refine ⟨h.1,?_,?_⟩
  · rintro rfl
    exact h.2.1 (shiftExtra ..).symm
  · intro t ne hit
    exact (pullInc ..).mpr (h.2.2 _ ((shift _).injective.ne ne) hit)

theorem normalize (m : Model) (h : Rules m) : ∃ u pick, Ordered u pick := by
  classical
  let f (d : Bool) (a : Fin 4) := (h.tagged d a).choose
  let b (d : Bool) := (orderChoices (f d)).choose
  let pick (d : Bool) := (orderChoices (f d)).choose_spec.choose
  have geq (d a) : b d (pick d a) = f d a := (orderChoices (f d)).choose_spec.choose_spec.1 a
  have select (d a) : good (pull m b) d (tag a) (tag a) (pick d a) := by
    apply pullGood
    simpa [geq] using (h.tagged d a).choose_spec
  refine ⟨pull m b,pick,⟨?_,select,fun d => (orderChoices (f d)).choose_spec.choose_spec.2⟩⟩
  constructor
  · intro p q l k pq lk
    exact h.square _ _ _ _ ((shift _).injective.ne pq) ((shift _).injective.ne lk)
  · intro d t
    obtain ⟨r,hr⟩ := h.incoming d (shift (b (!d)) t)
    exact ⟨(b d).symm r,by simpa [pull] using hr⟩
  · intro d t a ne
    have nt : shift (b (!d)) t ≠ tag a := fun eq => ne ((shift _).injective (eq.trans (shiftTag ..).symm))
    rcases h.supply _ _ _ nt with own|⟨r,hr⟩
    · exact Or.inl (by simpa using own)
    · refine Or.inr ⟨(b d).symm r,?_⟩
      cases d <;> simpa [via,pull,inc] using hr
  · exact fun d a => ⟨_,select d a⟩
  · intro d i y hy
    have orig : m.client (!d) (shift (b d) y) (b (!d) i) := by simpa [pull] using hy
    obtain ⟨r,hr⟩ := h.untagged d _ _ orig
    refine ⟨(b d).symm r,pullGood ?_⟩
    simpa using hr

end Cached8101.EightSquare
#print axioms Cached8101.EightSquare.normalize
