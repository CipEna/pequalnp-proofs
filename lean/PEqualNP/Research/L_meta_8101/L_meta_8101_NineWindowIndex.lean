import PEqualNP.Research.L_meta_8101.L_meta_8101_NineOwnerWindow
namespace Cached8101.Restricted
attribute [local irreducible] near

private theorem sortedFour (S : Finset V) (count : S.card = 4) (key : V → Nat) :
    ∃ e : Fin 4 ≃ ↥S, Monotone (fun i => key (e i)) := by
  classical
  let n (p : V) := 42 * key p + p.val
  have inj : Function.Injective n := by
    intro p q eq
    change 42 * key p + p.val = 42 * key q + q.val at eq
    exact Fin.ext (by omega)
  let I := S.image n
  have sz : I.card = 4 := (Finset.card_image_of_injective S inj).trans count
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

structure NineIndex {c} (m : NineWindow c) where
  x : Fin 9 → V
  w : Fin 5 ≃ ↥m.W
  inside : ∀ i, x i ∈ m.D
  inj : Function.Injective x
  tag : ∀ i : Fin 9, i.val < 5 → x i ∈ m.T
  r : Fin 9 → Fin 5
  b : Fin 9 → Fin 5
  right : ∀ i, (w (r i)).val = m.route (x i)
  pair : ∀ i, ∀ j, (w j).val ∈ m.B (x i) ↔ j = r i ∨ j = b i
  diff : ∀ i, r i ≠ b i
  start : r 0 = 0 ∧ b 0 = 1
  sorted : ∀ i j : Fin 9, i.val+1 = j.val → i.val ≠ 0 → i.val ≠ 4 →
    5*(r i).val+(b i).val ≤ 5*(r j).val+(b j).val

theorem indexWindow {c} (m : NineWindow c) : Nonempty (NineIndex m) := by
  classical
  obtain ⟨p,pt⟩ := Finset.card_pos.mp (m.tagged ▸ (by decide : 0 < 5))
  have pd := m.inside pt
  let R (x) := (m.B x).erase (m.route x)
  have remainder (x) (xd : x ∈ m.D) : (R x).card = 1 := by
    dsimp only [R]; rw [Finset.card_erase_of_mem (m.routes x xd),m.two x xd]
  let other (x : V) := if xd : x ∈ m.D then ((R x).orderIsoOfFin (remainder x xd) 0).val else x
  have good (x) (xd : x ∈ m.D) : R x = {other x} := by
    have pos : other x ∈ R x := by simp only [other,dite_eq_left xd]; exact ((R x).orderIsoOfFin (remainder x xd) 0).property
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨pos,fun z hz => Finset.card_le_one.mp (remainder x xd).le z hz _ pos⟩
  have split (x) (xd : x ∈ m.D) : m.B x = {m.route x, other x} := by
    rw [← good x xd]
    exact (Finset.insert_erase (m.routes x xd)).symm
  have diff (x) (xd : x ∈ m.D) : m.route x ≠ other x := fun eq =>
    Finset.notMem_erase _ _ (show m.route x ∈ R x from (good x xd) ▸ Finset.mem_singleton.mpr eq)
  let Z := (m.W.erase (m.route p)).erase (other p)
  have rw' := m.subset p pd (m.routes p pd)
  have ow (x) (xd : x ∈ m.D) := m.subset x xd (show other x ∈ m.B x by rw [split x xd]; simp)
  have rem : Z.card = 3 := by
    dsimp only [Z]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(diff p pd).symm,ow p pd⟩),Finset.card_erase_of_mem rw',m.owners]
  let e0 := Z.orderIsoOfFin rem
  let w0 (i : Fin 5) : ↥m.W := if h : i.val = 0 then ⟨m.route p,rw'⟩ else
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
    let i : Fin 5 := ⟨j.val+2,by omega⟩
    have index : (⟨i.val-2,by dsimp [i]; omega⟩ : Fin 3) = j := Fin.ext (by dsimp [i]; omega)
    refine ⟨i,Subtype.ext ?_⟩
    simp only [w0,show i.val ≠ 0 by dsimp [i]; omega,show i.val ≠ 1 by dsimp [i]; omega,dite_false,index]
    exact congrArg Subtype.val (e0.apply_symm_apply t)
  let w := Equiv.ofBijective w0 ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,by simp [m.owners]⟩)
  let r (x : V) := if xd : x ∈ m.D then w.symm ⟨m.route x,m.subset x xd (m.routes x xd)⟩ else 0
  let b (x : V) := if xd : x ∈ m.D then w.symm ⟨other x,ow x xd⟩ else 0
  have rr (x) (xd : x ∈ m.D) : (w (r x)).val = m.route x := by simp [r,xd]
  have bb (x) (xd : x ∈ m.D) : (w (b x)).val = other x := by simp [b,xd]
  let key (x : V) := 5*(r x).val+(b x).val
  obtain ⟨e,se⟩ := sortedFour (m.T.erase p) (by rw [Finset.card_erase_of_mem pt,m.tagged]) key
  obtain ⟨g,sg⟩ := sortedFour (m.D \ m.T) (by rw [Finset.card_sdiff_of_subset m.inside,m.points,m.tagged]) key
  let x (i : Fin 9) : V := if z : i.val = 0 then p else if s : i.val < 5 then (e ⟨i.val-1,by omega⟩).val else (g ⟨i.val-5,by omega⟩).val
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
      | have h := congrArg Fin.val (g.injective (Subtype.ext eq)); change i.val-5 = j.val-5 at h; exact Fin.ext (by omega)
  refine ⟨⟨x,w,xd,xi,?_,fun i => r (x i),fun i => b (x i),fun i => rr _ (xd i),?_,?_,?_,?_⟩⟩
  · intro i hi
    dsimp only [x]; split
    · exact pt
    · exact (Finset.mem_erase.mp (e _).property).2
  · intro i j
    rw [split _ (xd i),Finset.mem_insert,Finset.mem_singleton,← rr _ (xd i),← bb _ (xd i)]
    exact or_congr ⟨fun h => w.injective (Subtype.ext h),fun h => h ▸ rfl⟩
      ⟨fun h => w.injective (Subtype.ext h),fun h => h ▸ rfl⟩
  · intro i eq
    exact diff _ (xd i) ((rr _ (xd i)).symm.trans ((congrArg (fun j => (w j).val) eq).trans (bb _ (xd i))))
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
    by_cases low : i.val < 5
    · have jl : j.val < 5 := by omega
      simp only [dite_eq_left low,dite_eq_left jl]
      exact se (show (⟨i.val-1,by omega⟩ : Fin 4) ≤ ⟨j.val-1,by omega⟩ from by change i.val-1 ≤ j.val-1; omega)
    · have jl : ¬j.val < 5 := by omega
      simp only [dite_eq_right low,dite_eq_right jl]
      exact sg (show (⟨i.val-5,by omega⟩ : Fin 4) ≤ ⟨j.val-5,by omega⟩ from by change i.val-5 ≤ j.val-5; omega)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.indexWindow
