import PEqualNP.Research.L_meta_8101.L_meta_8101_EightOwnerWindow
namespace Cached8101.Restricted
attribute [local irreducible] near

private theorem sortedSubset {k : Nat} (S : Finset V) (count : S.card = k) (key : V → Nat) :
    ∃ e : Fin k ≃ ↥S, Monotone (fun i => key (e i)) := by
  classical
  let n (p : V) := 42 * key p + p.val
  have inj : Function.Injective n := by
    intro p q eq
    change 42 * key p + p.val = 42 * key q + q.val at eq
    exact Fin.ext (by omega)
  let I := S.image n
  have sz : I.card = k := (Finset.card_image_of_injective S inj).trans count
  let pick : ↥S → ↥I := fun p => ⟨n p,Finset.mem_image_of_mem _ p.property⟩
  have bij : Function.Bijective pick := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    intro z
    obtain ⟨p,ps,np⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨p,ps⟩,Subtype.ext np⟩
  let f := Equiv.ofBijective pick bij
  let e := (I.orderIsoOfFin sz).toEquiv.trans f.symm
  have val (i) : n (e i) = ((I.orderIsoOfFin sz i).val) := congrArg Subtype.val (f.apply_symm_apply _)
  refine ⟨e,fun i j ij => ?_⟩
  have le := (I.orderIsoOfFin sz).monotone ij
  change ((I.orderIsoOfFin sz i).val) ≤ ((I.orderIsoOfFin sz j).val) at le
  rw [← val,← val] at le
  change 42 * key (e i) + (e i).val.val ≤ 42 * key (e j) + (e j).val.val at le
  change key (e i) ≤ key (e j)
  omega

structure EightIndex {c} (m : EightWindow c) where
  x : Fin 8 → V
  w : Fin 4 ≃ ↥m.W
  inside : ∀ i, x i ∈ m.D
  inj : Function.Injective x
  tag : ∀ i : Fin 8, i.val < 4 → x i ∈ m.T
  r : Fin 8 → Fin 4
  b : Fin 8 → Fin 4
  right : ∀ i, (w (r i)).val = m.route (x i)
  pair : ∀ i, ∀ j, (w j).val ∈ m.B (x i) ↔ j = r i ∨ j = b i
  start : r 0 = 0 ∧ b 0 = 1
  sorted : ∀ i j : Fin 8, i.val+1 = j.val → i.val ≠ 0 → i.val ≠ 3 →
    4*(r i).val+(b i).val ≤ 4*(r j).val+(b j).val

theorem indexEightWindow {c} (m : EightWindow c) : Nonempty (EightIndex m) := by
  classical
  have pick : ∃ p ∈ m.T, 1 < (m.B p).card := by
    by_contra! no
    have sub : m.T ⊆ m.D.filter (fun x => (m.B x).card ≤ 1) := fun p pt =>
      Finset.mem_filter.mpr ⟨m.inside pt,no p pt⟩
    have bound := (Finset.card_le_card sub).trans m.thin
    rw [m.tagged] at bound
    omega
  obtain ⟨p,pt,pairCount⟩ := pick
  have pd := m.inside pt
  let R (x) := (m.B x).erase (m.route x)
  have remCap (x) (xd : x ∈ m.D) : (R x).card ≤ 1 := by
    have cap := m.two x xd
    dsimp only [R]; rw [Finset.card_erase_of_mem (m.routes x xd)]
    omega
  let other (x : V) := if nz : (R x).Nonempty then nz.choose else m.route x
  have ifMem (x) (z) (hz : z ∈ R x) (xd : x ∈ m.D) : z = other x := by
    have nz : (R x).Nonempty := ⟨z,hz⟩
    exact Finset.card_le_one.mp (remCap x xd) _ hz _ (by simpa only [other,dite_eq_left nz] using nz.choose_spec)
  have insideB (x) (xd : x ∈ m.D) : other x ∈ m.B x := by
    dsimp only [other]
    split
    · rename_i nz
      exact (Finset.mem_erase.mp nz.choose_spec).2
    · exact m.routes x xd
  have split (x) (xd : x ∈ m.D) : m.B x = {m.route x, other x} := by
    ext z
    rw [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hz
      by_cases e : z = m.route x
      · exact .inl e
      · exact .inr (ifMem x z (Finset.mem_erase.mpr ⟨e,hz⟩) xd)
    · rintro (rfl|rfl)
      · exact m.routes x xd
      · exact insideB x xd
  have diff : m.route p ≠ other p := by
    intro eq
    have card := split p pd
    rw [← eq,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at card
    rw [card,Finset.card_singleton] at pairCount
    omega
  let Z := (m.W.erase (m.route p)).erase (other p)
  have rw' := m.subset p pd (m.routes p pd)
  have ow (x) (xd : x ∈ m.D) := m.subset x xd (show other x ∈ m.B x by rw [split x xd]; simp)
  have rem : Z.card = 2 := by
    dsimp only [Z]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨diff.symm,ow p pd⟩),Finset.card_erase_of_mem rw',m.owners]
  let e0 := Z.orderIsoOfFin rem
  let w0 (i : Fin 4) : ↥m.W := if h : i.val = 0 then ⟨m.route p,rw'⟩ else
    if g : i.val = 1 then ⟨other p,ow p pd⟩ else
      let t := e0 ⟨i.val-2,by omega⟩
      ⟨t.val,(Finset.mem_erase.mp (Finset.mem_erase.mp t.property).2).2⟩
  have sur : Function.Surjective w0 := by
    rintro ⟨v,vw⟩
    by_cases vr : v = m.route p
    · exact ⟨0,Subtype.ext (by simp [w0,vr])⟩
    by_cases vo : v = other p
    · exact ⟨1,Subtype.ext (by simp [w0,vo])⟩
    let t : ↥Z := ⟨v,Finset.mem_erase.mpr ⟨vo,Finset.mem_erase.mpr ⟨vr,vw⟩⟩⟩
    let j := e0.symm t
    let i : Fin 4 := ⟨j.val+2,by omega⟩
    have index : (⟨i.val-2,by dsimp [i]; omega⟩ : Fin 2) = j := Fin.ext (by dsimp [i]; omega)
    refine ⟨i,Subtype.ext ?_⟩
    simp only [w0,show i.val ≠ 0 by dsimp [i]; omega,show i.val ≠ 1 by dsimp [i]; omega,dite_false,index]
    exact congrArg Subtype.val (e0.apply_symm_apply t)
  let w := Equiv.ofBijective w0 ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,by simp [m.owners]⟩)
  let r (x : V) := if xd : x ∈ m.D then w.symm ⟨m.route x,m.subset x xd (m.routes x xd)⟩ else 0
  let b (x : V) := if xd : x ∈ m.D then w.symm ⟨other x,ow x xd⟩ else 0
  have rr (x) (xd : x ∈ m.D) : (w (r x)).val = m.route x := by simp [r,xd]
  have bb (x) (xd : x ∈ m.D) : (w (b x)).val = other x := by simp [b,xd]
  let key (x : V) := 4*(r x).val+(b x).val
  obtain ⟨e,se⟩ := sortedSubset (m.T.erase p) (by rw [Finset.card_erase_of_mem pt,m.tagged]) key
  obtain ⟨g,sg⟩ := sortedSubset (m.D \ m.T) (by rw [Finset.card_sdiff_of_subset m.inside,m.points,m.tagged]) key
  let x (i : Fin 8) : V := if z : i.val = 0 then p else if s : i.val < 4 then (e ⟨i.val-1,by omega⟩).val else (g ⟨i.val-4,by omega⟩).val
  have xd (i) : x i ∈ m.D := by
    dsimp only [x]; split <;> rename_i h
    · exact pd
    · split
      · exact m.inside (Finset.mem_erase.mp (e _).property).2
      · exact (Finset.mem_sdiff.mp (g _).property).1
  have xi : Function.Injective x := by
    intro i j eq
    unfold x at eq
    split at eq <;> try split at eq <;> try split at eq <;> try split at eq
    all_goals first
      | exact Fin.ext (by omega)
      | exact ((Finset.mem_erase.mp (e _).property).1 eq).elim
      | exact ((Finset.mem_erase.mp (e _).property).1 eq.symm).elim
      | exact ((Finset.mem_sdiff.mp (g _).property).2 (eq ▸ pt)).elim
      | exact ((Finset.mem_sdiff.mp (g _).property).2 (eq.symm ▸ pt)).elim
      | exact ((Finset.mem_sdiff.mp (g _).property).2 (eq ▸ (Finset.mem_erase.mp (e _).property).2)).elim
      | exact ((Finset.mem_sdiff.mp (g _).property).2 (eq.symm ▸ (Finset.mem_erase.mp (e _).property).2)).elim
      | have h := congrArg Fin.val (e.injective (Subtype.ext eq)); change i.val-1 = j.val-1 at h; exact Fin.ext (by omega)
      | have h := congrArg Fin.val (g.injective (Subtype.ext eq)); change i.val-4 = j.val-4 at h; exact Fin.ext (by omega)
  refine ⟨⟨x,w,xd,xi,?_,fun i => r (x i),fun i => b (x i),fun i => rr _ (xd i),?_,?_,?_⟩⟩
  · intro i hi
    dsimp only [x]; split
    · exact pt
    · exact (Finset.mem_erase.mp (e _).property).2
  · intro i j
    rw [split _ (xd i),Finset.mem_insert,Finset.mem_singleton,← rr _ (xd i),← bb _ (xd i)]
    exact or_congr ⟨fun h => w.injective (Subtype.ext h),fun h => h ▸ rfl⟩
      ⟨fun h => w.injective (Subtype.ext h),fun h => h ▸ rfl⟩
  · have z : x 0 = p := by simp [x]
    rw [z]
    refine ⟨w.injective (Subtype.ext ?_),w.injective (Subtype.ext ?_)⟩
    · exact rr p pd
    · exact bb p pd
  · intro i j adj iz iz4
    change key (x i) ≤ key (x j)
    dsimp only [x]
    have jz : j.val ≠ 0 := by omega
    simp only [dite_eq_right iz,dite_eq_right jz]
    by_cases low : i.val < 4
    · have jl : j.val < 4 := by omega
      simp only [dite_eq_left low,dite_eq_left jl]
      exact se (show (⟨i.val-1,by omega⟩ : Fin 3) ≤ ⟨j.val-1,by omega⟩ from by change i.val-1 ≤ j.val-1; omega)
    · have jl : ¬j.val < 4 := by omega
      simp only [dite_eq_right low,dite_eq_right jl]
      exact sg (show (⟨i.val-4,by omega⟩ : Fin 4) ≤ ⟨j.val-4,by omega⟩ from by change i.val-4 ≤ j.val-4; omega)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.indexEightWindow
