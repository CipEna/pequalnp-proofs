import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreeModel
namespace Cached8101.ThreeBackup

def extend {n} (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (4+n)) :=
  finSumFinEquiv.symm.trans ((a.sumCongr b).trans finSumFinEquiv)

theorem extendLeft {n} (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin n)) (i : Fin 4) :
    extend a b (Fin.castAdd n i) = Fin.castAdd n (a i) := by
  simp [extend,finSumFinEquiv_symm_apply_castAdd]

theorem extendRight {n} (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin n)) (r : Fin n) :
    extend a b (Fin.natAdd 4 r) = Fin.natAdd 4 (b r) := by
  simp [extend,finSumFinEquiv_symm_apply_natAdd]

def rows (a : Equiv.Perm (Fin 4)) := extend a (Equiv.refl (Fin 4))
@[simp] theorem rowsTag (a : Equiv.Perm (Fin 4)) (p : Fin 4) : rows a (tagP p) = tagP (a p) := extendLeft .. 
@[simp] theorem colsTag (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin 3)) (p : Fin 4) :
    extend a b (tagL p) = tagL (a p) := extendLeft ..
@[simp] theorem colsExtra (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin 3)) (r : Fin 3) :
    extend a b (extra r) = extra (b r) := extendRight ..

def pull (m : Model) (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin 3)) : Model :=
  ⟨fun p l => m.edge (rows a p) (extend a b l),fun t r => m.client (rows a t) (b r)⟩

theorem moveGood {m : Model} {a : Equiv.Perm (Fin 4)} {b : Equiv.Perm (Fin 3)} {p r}
    (h : good m (a p) (b r)) : good (pull m a b) p r := by
  refine ⟨by simpa [pull] using h.1,?_⟩
  intro t ne ht
  have n : rows a t ≠ tagP (a p) := fun e => ne ((rows a).injective (e.trans (rowsTag a p).symm))
  simpa [pull] using h.2 _ n ht

theorem pullConditions {m : Model} (h : Conditions m) (a : Equiv.Perm (Fin 4)) (b : Equiv.Perm (Fin 3)) :
    Conditions (pull m a b) := by
  constructor
  · intro p q l k pq lk
    exact h.square _ _ _ _ ((rows a).injective.ne pq) ((extend a b).injective.ne lk)
  · intro t p ne
    have n : rows a t ≠ tagP (a p) := fun e => ne ((rows a).injective (e.trans (rowsTag a p).symm))
    rcases h.supply _ _ n with own|⟨r,hit⟩
    · left; simpa [pull] using own
    · right; exact ⟨b.symm r, by simpa [via,pull] using hit⟩
  · intro p
    obtain ⟨r,hr⟩ := h.located (a p)
    exact ⟨b.symm r,moveGood (by simpa using hr)⟩
  · intro t
    obtain ⟨r,hr⟩ := h.incoming (rows a t)
    exact ⟨b.symm r,by simpa [pull] using hr⟩

theorem align (m : Model) (h : Conditions m) :
    ∃ m' : Model, Conditions m' ∧ good m' 0 0 ∧ good m' 1 0 := by
  classical
  let g (p : Fin 4) := (h.located p).choose
  have hg (p : Fin 4) : good m p (g p) := (h.located p).choose_spec
  obtain ⟨i,j,ij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by decide)
  let u := Equiv.swap (0 : Fin 4) i
  let a := (Equiv.swap (1 : Fin 4) (u.symm j)).trans u
  let b := Equiv.swap (0 : Fin 3) (g i)
  have uj : (0 : Fin 4) ≠ u.symm j := by
    intro e
    have z := congrArg u e
    simpa [u,ij] using z
  have a0 : a 0 = i := by
    change u (Equiv.swap 1 (u.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) uj]
    exact Equiv.swap_apply_left ..
  have a1 : a 1 = j := by simp [a]
  have b0 : b 0 = g i := Equiv.swap_apply_left ..
  refine ⟨pull m a b,pullConditions h a b,moveGood ?_,moveGood ?_⟩
  · simpa [a0,b0] using hg i
  · simpa [a1,b0,eq] using hg j
end Cached8101.ThreeBackup
#print axioms Cached8101.ThreeBackup.align
