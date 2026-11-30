import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquareRules
namespace Cached8101.EQ8
def extras (d : Bool) : Nat := 3
def size (d : Bool) := 5 + extras d
def labels (d : Bool) := 2 + extras (!d)

structure Model where
  edge : Nat → Nat → Prop
  mem : Bool → Nat → Nat → Prop
  loc : Bool → Nat → Nat → Nat → Prop

def adj (m : Model) (d : Bool) (p y : Nat) := if d then m.edge y p else m.edge p y

def canOmit (m : Model) (d : Bool) (p q r : Nat) : Prop :=
  m.mem d p r ∧ ¬ m.mem d q r ∧ (2 ≤ r → adj m d q (r+3)) ∧
  (r = 1 → ∀ t, t < size (!d) → m.mem (!d) t 1 → adj m d q t)

structure Rules (m : Model) : Prop where
  rect : ∀ p q x y, p < size false → q < size false → x < size true → y < size true →
    p ≠ q → x ≠ y → ¬ m.edge p x ∨ ¬ m.edge p y ∨ ¬ m.edge q x ∨ ¬ m.edge q y
  cover : ∀ d p, p < size d → m.mem d p 0 ∨ m.mem d p 1
  pure : ∀ d p y, p < size d → y < size (!d) → m.mem (!d) y 1 → m.mem d p 0
  tags : ∀ d p, p < 5 → ∃ r < labels d, m.loc d p p r
  extra : ∀ d i y, i < extras d → y < size (!d) → m.mem (!d) y (2+i) → ∃ r < labels d, m.loc d (5+i) y r
  self : ∀ d p y r, m.loc d p y r → m.mem d p r
  avoidH : ∀ d p y, m.loc d p y 1 → ¬ m.mem (!d) y 1
  avoidOwn : ∀ d p i, i < extras (!d) → ¬ m.loc d p (5+i) (2+i)
  others : ∀ d p y r q, p < size d → q < size d → q ≠ p → m.loc d p y r → m.mem d q r → adj m d q y
  mixed : ∀ d p y t, p < size d → t < size (!d) → m.loc d p y 0 → ¬m.mem (!d) t 1
  supply : ∀ d p q, p < 5 → q < size d → q ≠ p → adj m d q p ∨ ∃ r < labels d, canOmit m d p q r
  full : ∀ d p, p < size d → m.mem d p 0
  cap : ∀ d p y, p < size d → ¬m.loc d p y 0

structure Ordering (m : Model) : Prop where
  first : ∀ p q r s, p < q → q < 5 → m.loc false p p r → m.loc false q q s → r ≤ s
  second : ∀ p q r a b, p < q → q < 5 → m.loc false p p r → m.loc false q q r →
    m.loc true p p a → m.loc true q q b → a ≤ b

def rename (σ : Equiv.Perm (Fin 5)) (p : Nat) := if h : p < 5 then (σ ⟨p,h⟩).val else p

theorem renameLarge (σ : Equiv.Perm (Fin 5)) {p : Nat} (large : 5 ≤ p) : rename σ p = p := by
  simp [rename,Nat.not_lt.mpr large]

theorem renameBound (σ : Equiv.Perm (Fin 5)) {p N : Nat} (hp : p < N) (bound : 5 ≤ N) : rename σ p < N := by
  unfold rename
  split
  · exact lt_of_lt_of_le (Fin.isLt _) bound
  · exact hp

theorem renameInj (σ : Equiv.Perm (Fin 5)) : Function.Injective (rename σ) := by
  intro p q e
  unfold rename at e
  split at e <;> split at e
  · exact congrArg Fin.val (σ.injective (Fin.ext e))
  · omega
  · omega
  · exact e

theorem sortable (m : Model) (h : Rules m) : ∃ n, Rules n ∧ Ordering n := by
  classical
  let pick (d : Bool) (p : Fin 5) := (h.tags d p.val p.isLt).choose
  have good (d) (p : Fin 5) : pick d p < labels d ∧ m.loc d p.val p.val (pick d p) :=
    (h.tags d p.val p.isLt).choose_spec
  let key (p : Fin 5) := 5 * pick false p + pick true p
  obtain ⟨σ,sort⟩ := FiveSquare.sortKeys key
  let E := rename σ
  have bound (d) {p} (hp : p < size d) : E p < size d := renameBound σ hp (by simp [size])
  have et (p : Fin 5) : E p.val = (σ p).val := by simp [E,rename,p.isLt]
  have ex (i : Nat) : E (5+i) = 5+i := renameLarge σ (by omega)
  let n : Model := {
    edge := fun p y => m.edge (E p) (E y)
    mem := fun d p r => m.mem d (E p) r
    loc := fun d p y r => m.loc d (E p) (E y) r ∧ ∀ hp : p < 5, r = pick d (σ ⟨p,hp⟩)
  }
  have translate (d p y) : adj n d p y ↔ adj m d (E p) (E y) := by cases d <;> rfl
  refine ⟨n,?_,?_⟩
  · constructor
    · exact fun _ _ _ _ a b u v pq xy => h.rect _ _ _ _ (bound _ a) (bound _ b) (bound _ u) (bound _ v)
        ((renameInj σ).ne pq) ((renameInj σ).ne xy)
    · exact fun d _ p => h.cover d _ (bound _ p)
    · exact fun d _ _ p y => h.pure d _ _ (bound _ p) (bound _ y)
    · intro d p hp
      let t : Fin 5 := ⟨p,hp⟩
      refine ⟨pick d (σ t),(good d (σ t)).1,?_,fun _ => rfl⟩
      change m.loc d (E t.val) (E t.val) _
      rw [et]
      exact (good d (σ t)).2
    · intro d i y hi hy hit
      obtain ⟨r,rb,hr⟩ := h.extra d i _ hi (bound _ hy) hit
      exact ⟨r,rb,by rw [ex]; exact hr,fun bad => by omega⟩
    · exact fun d p y r hr => h.self d (E p) (E y) r hr.1
    · exact fun d p y hr => h.avoidH d (E p) (E y) hr.1
    · intro d p i hi hr
      exact h.avoidOwn d (E p) i hi (by have b := hr.1; rwa [ex] at b)
    · exact fun d p y r q hp hq qp hr mq => (translate d q y).mpr
        (h.others d _ _ r _ (bound _ hp) (bound _ hq) ((renameInj σ).ne qp) hr.1 mq)
    · exact fun d p y t hp ht hr => h.mixed d (E p) (E y) (E t) (bound _ hp) (bound _ ht) hr.1
    · intro d p q hp hq qp
      rcases h.supply d (E p) (E q) (renameBound σ hp (le_refl _)) (bound _ hq) ((renameInj σ).ne qp) with edge|⟨r,rb,mc⟩
      · exact .inl ((translate ..).mpr edge)
      · refine .inr ⟨r,rb,mc.1,mc.2.1,?_,?_⟩
        · intro big
          apply (translate ..).mpr
          rw [show E (r+3) = r+3 from renameLarge σ (by omega)]
          exact mc.2.2.1 big
        · intro one t tb th
          exact (translate ..).mpr (mc.2.2.2 one (E t) (bound _ tb) th)
    · exact fun d p hp => h.full d (E p) (bound _ hp)
    · exact fun d p y hp l => h.cap d (E p) (E y) (bound _ hp) l.1
  · have mono {p q : Fin 5} (pq : p < q) : key (σ p) ≤ key (σ q) := sort pq.le
    have small (p) : pick true (σ p) < 5 := lt_of_lt_of_le (good true (σ p)).1 (by decide)
    constructor
    · intro p q r s pq hq hp hs
      have pp : p < 5 := pq.trans hq
      let i : Fin 5 := ⟨p,pp⟩
      let j : Fin 5 := ⟨q,hq⟩
      have le := mono (p := i) (q := j) pq
      change 5 * pick false (σ i) + pick true (σ i) ≤ 5 * pick false (σ j) + pick true (σ j) at le
      have := small i
      have := small j
      have er : r = pick false (σ i) := hp.2 pp
      have es : s = pick false (σ j) := hs.2 hq
      omega
    · intro p q r a b pq hq hp hs ha hb
      have pp : p < 5 := pq.trans hq
      let i : Fin 5 := ⟨p,pp⟩
      let j : Fin 5 := ⟨q,hq⟩
      have le := mono (p := i) (q := j) pq
      change 5 * pick false (σ i) + pick true (σ i) ≤ 5 * pick false (σ j) + pick true (σ j) at le
      have er : r = pick false (σ i) := hp.2 pp
      have es : r = pick false (σ j) := hs.2 hq
      have ea : a = pick true (σ i) := ha.2 pp
      have eb : b = pick true (σ j) := hb.2 hq
      omega

end Cached8101.EQ8
#print axioms Cached8101.EQ8.sortable
