import PEqualNP.Defs
namespace Cached8101.FiveSquare

def tag (p : Fin 5) : Fin 7 := Fin.castAdd 2 p
def extra (r : Fin 2) : Fin 7 := Fin.natAdd 5 r
def owned (r : Fin 2) : Fin 4 := Fin.natAdd 2 r

structure Model where
  edge : Fin 7 → Fin 7 → Prop
  member : Bool → Fin 7 → Fin 4 → Prop
  loc : Bool → Fin 7 → Fin 7 → Fin 4 → Prop

def adj (m : Model) (d : Bool) (p y : Fin 7) := if d then m.edge y p else m.edge p y

structure Rules (m : Model) : Prop where
  rect : ∀ p q x y, p ≠ q → x ≠ y → ¬m.edge p x ∨ ¬m.edge p y ∨ ¬m.edge q x ∨ ¬m.edge q y
  cover : ∀ d p, m.member d p 0 ∨ m.member d p 1
  full : ∀ p, m.member false p 0
  pure : ∀ d p y, m.member (!d) y 1 → m.member d p 0
  tags : ∀ d p, ∃ r, m.loc d (tag p) (tag p) r
  extras : ∀ d i y, m.member (!d) y (owned i) → ∃ r, m.loc d (extra i) y r
  self : ∀ d p y r, m.loc d p y r → m.member d p r
  avoidH : ∀ d p y, m.loc d p y 1 → ¬m.member (!d) y 1
  avoidOwn : ∀ d p i, ¬m.loc d p (extra i) (owned i)
  others : ∀ d p y r q, q ≠ p → m.loc d p y r → m.member d q r → adj m d q y
  fullCap : ∀ p y, ¬m.loc false p y 0
  mixedCap : ∀ p y q, m.loc true p y 0 → ¬m.member false q 1

structure Ordering (m : Model) : Prop where
  first : ∀ p q r s, p < q → m.loc false (tag p) (tag p) r → m.loc false (tag q) (tag q) s → r ≤ s
  second : ∀ p q r a b, p < q → m.loc false (tag p) (tag p) r → m.loc false (tag q) (tag q) r →
    m.loc true (tag p) (tag p) a → m.loc true (tag q) (tag q) b → a ≤ b

def extend (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 7) :=
  finSumFinEquiv.symm.trans ((σ.sumCongr (Equiv.refl (Fin 2))).trans finSumFinEquiv)

theorem extendTag (σ : Equiv.Perm (Fin 5)) (i : Fin 5) : extend σ (tag i) = tag (σ i) := by
  change finSumFinEquiv ((σ.sumCongr (Equiv.refl (Fin 2))) ((@finSumFinEquiv 5 2).symm (Fin.castAdd 2 i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem extendExtra (σ : Equiv.Perm (Fin 5)) (i : Fin 2) : extend σ (extra i) = extra i := by
  change finSumFinEquiv ((σ.sumCongr (Equiv.refl (Fin 2))) ((@finSumFinEquiv 5 2).symm (Fin.natAdd 5 i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem sortKeys (key : Fin 5 → Nat) : ∃ σ : Equiv.Perm (Fin 5), Monotone (key ∘ σ) := by
  classical
  let number (i : Fin 5) := 5 * key i + i.val
  have inj : Function.Injective number := by
    intro a b eq
    change 5 * key a + a.val = 5 * key b + b.val at eq
    exact Fin.ext (by omega)
  let I := Finset.univ.image number
  have count : I.card = 5 := by simp [I,Finset.card_image_of_injective _ inj]
  let sorted := I.orderIsoOfFin count
  let enc (i : Fin 5) : ↥I := ⟨number i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have bij : Function.Bijective enc := by
    constructor
    · exact fun _ _ e => inj (congrArg Subtype.val e)
    · intro y
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective enc bij
  let σ := sorted.toEquiv.trans e.symm
  have represents (i) : number (σ i) = (sorted i).val := congrArg Subtype.val (e.apply_symm_apply (sorted i))
  refine ⟨σ,?_⟩
  intro i j ij
  have le : (sorted i).val ≤ (sorted j).val := sorted.monotone ij
  rw [← represents,← represents] at le
  change 5 * key (σ i) + (σ i).val ≤ 5 * key (σ j) + (σ j).val at le
  change key (σ i) ≤ key (σ j)
  omega

theorem sortable (m : Model) (h : Rules m) : ∃ n, Rules n ∧ Ordering n := by
  classical
  let choose (d : Bool) (i : Fin 5) := (h.tags d i).choose
  let key (i : Fin 5) := (choose false i).val * 4 + (choose true i).val
  obtain ⟨σ,sorted⟩ := sortKeys key
  let E := extend σ
  have et (i) : E (tag i) = tag (σ i) := extendTag σ i
  have ex (i) : E (extra i) = extra i := extendExtra σ i
  let n : Model := {
    edge := fun p y => m.edge (E p) (E y)
    member := fun d p r => m.member d (E p) r
    loc := fun d p y r => m.loc d (E p) (E y) r ∧ ∀ i, p = tag i → r = choose d (σ i)
  }
  have mono {p q : Fin 5} (pq : p < q) : key (σ p) ≤ key (σ q) :=
    sorted pq.le
  have val {d p r} (hr : n.loc d (tag p) (tag p) r) : r = choose d (σ p) := hr.2 p rfl
  refine ⟨n,?_,?_⟩
  · constructor
    · exact fun _ _ _ _ pq xy => h.rect _ _ _ _ (E.injective.ne pq) (E.injective.ne xy)
    · exact fun d p => h.cover d (E p)
    · exact fun p => h.full (E p)
    · exact fun d p y => h.pure d (E p) (E y)
    · intro d p
      refine ⟨choose d (σ p),?_,?_⟩
      · rw [et]
        exact (h.tags d (σ p)).choose_spec
      · intro i hi
        have eq : p = i := Fin.ext (congrArg (fun z : Fin 7 => z.val) hi)
        rw [eq]
    · intro d i y hy
      obtain ⟨r,hr⟩ := h.extras d i (E y) hy
      refine ⟨r,?_,?_⟩
      · rw [ex]
        exact hr
      · intro j eq
        have bad := congrArg Fin.val eq
        change 5 + i.val = j.val at bad
        omega
    · exact fun d p y r hr => h.self d (E p) (E y) r hr.1
    · exact fun d p y hr => h.avoidH d (E p) (E y) hr.1
    · intro d p i hr
      have b := hr.1
      rw [ex] at b
      exact h.avoidOwn d (E p) i b
    · intro d p y r q qp hr hq
      have out := h.others d (E p) (E y) r (E q) (E.injective.ne qp) hr.1 hq
      cases d <;> exact out
    · exact fun p y hloc => h.fullCap (E p) (E y) hloc.1
    · exact fun p y q hloc => h.mixedCap (E p) (E y) (E q) hloc.1
  · constructor
    · intro p q r s pq hp hq
      have b := mono pq
      simp only [key] at b
      rw [val hp,val hq]
      exact show (choose false (σ p)).val ≤ (choose false (σ q)).val by omega
    · intro p q r a b pq hp hq ha hb
      have order := mono pq
      simp only [key] at order
      rw [← val hp,← val hq] at order
      rw [val ha,val hb]
      exact show (choose true (σ p)).val ≤ (choose true (σ q)).val by omega

theorem fourList {P : Fin 4 → Prop} (h : ∃ i, P i) : P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  obtain ⟨i,hi⟩ := h
  fin_cases i
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr (.inl hi))
  · exact .inr (.inr (.inr hi))

end Cached8101.FiveSquare
#print axioms Cached8101.FiveSquare.sortable
