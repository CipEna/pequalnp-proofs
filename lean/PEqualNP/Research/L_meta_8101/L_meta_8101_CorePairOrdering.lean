import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairGeometry
namespace Cached8101.CorePair
open SixCore (core)
variable {K : Candidate} {f : V → OperandId 20} {c : Bool} {s : Shape}

structure Ordered (K : Candidate) (f : V → OperandId 20) (c : Bool) (s : Shape) extends Index K f c s where
  r : Bool → Nat → Nat
  ok : ∀ d p, p < s.n d → s.allowed d (r d p)
  localizes : ∀ d p, p < s.n d → loc toIndex d p (r d p)
  sorted : ∀ p q, p < s.k → q < s.k → p ≤ q →
    r false p ≤ r false q ∧ (r false p = r false q → r true p ≤ r true q)

private theorem sortedFin {n : Nat} (low : n ≤ 100) (key : Fin n → Nat) :
    ∃ π : Equiv.Perm (Fin n), Monotone (key ∘ π) := by
  classical
  let code (i : Fin n) := 100*key i+i.val
  have inj : Function.Injective code := by
    intro i j h
    change 100*key i+i.val=100*key j+j.val at h
    exact Fin.ext (by omega)
  let H := Finset.univ.image code
  have sz : H.card=n := by dsimp only [H]; rw [Finset.card_image_of_injective _ inj]; simp
  let emb (i : Fin n) : ↥H := ⟨code i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have bij : Function.Bijective emb := by
    refine ⟨fun i j h => inj (congrArg Subtype.val h),?_⟩
    intro z
    obtain ⟨i,_,iz⟩ := Finset.mem_image.mp z.property
    exact ⟨i,Subtype.ext iz⟩
  let F := Equiv.ofBijective emb bij
  let order := H.orderIsoOfFin sz
  let π := order.toEquiv.trans F.symm
  have eq (i) : code (π i) = (order i).val := congrArg Subtype.val (F.apply_symm_apply _)
  refine ⟨π,fun i j ij => ?_⟩
  have h := order.monotone ij
  change (order i).val ≤ (order j).val at h
  rw [←eq,←eq] at h
  change 100*key (π i)+(π i).val ≤ 100*key (π j)+(π j).val at h
  change key (π i) ≤ key (π j)
  have := (π i).isLt; have := (π j).isLt; omega

theorem orderedIndex (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (I : Index K f c s) (small : s.k+s.a+s.b ≤ 99) : Nonempty (Ordered K f c s) := by
  classical
  let r (d p) := if hp : p < s.n d then (someLoc I ho pref d p hp).choose else 0
  have good (d p) (hp : p < s.n d) : s.allowed d (r d p) ∧ loc I d p (r d p) := by
    simpa only [r,dite_eq_left hp] using (someLoc I ho pref d p hp).choose_spec
  let key (i : Fin s.k) := 100*r false i.val+r true i.val
  obtain ⟨π,ordering⟩ := sortedFin (by omega : s.k ≤ 100) key
  have bound (p) (hp : p < s.k) : r true p < 100 := by
    have h := (good true p (baseK _ hp)).1
    simp only [Shape.allowed,Shape.base,Shape.ex,Shape.u,Bool.not_true,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at h
    omega
  let t (p : Nat) := if hp : p < s.k then (π ⟨p,hp⟩).val else p
  have below (p) (hp : p < s.k) : t p < s.k := by
    dsimp only [t]; rw [dif_pos hp]; exact (π _).isLt
  have outside (p) (hp : ¬p < s.k) : t p = p := by simp only [t,dite_eq_right hp]
  have inRange (d p) (hp : p < s.n d) : t p < s.n d := by
    by_cases h : p < s.k
    · exact baseK _ (below _ h)
    · rwa [outside p h]
  have inj : Function.Injective t := by
    intro p q eq
    by_cases hp : p < s.k <;> by_cases hq : q < s.k
    · have ix : π ⟨p,hp⟩ = π ⟨q,hq⟩ := Fin.ext (by simpa only [t,dite_eq_left hp,dite_eq_left hq] using eq)
      exact congrArg Fin.val (π.injective ix)
    · have b := below p hp; rw [outside q hq] at eq; omega
    · have b := below q hq; rw [outside p hp] at eq; omega
    · simpa only [outside _ hp,outside _ hq] using eq
  let J : Index K f c s := {
    v := fun d p => I.v d (t p)
    label := I.label
    inside := fun d p hp => I.inside d _ (inRange d p hp)
    inj := fun d p q hp hq h => inj (I.inj d _ _ (inRange d p hp) (inRange d q hq) h)
    pairedVertex := fun d p hp => I.pairedVertex d _ (below p hp)
    extra := fun d i hi => by rw [outside _ (show ¬ s.k+i<s.k by omega)]; exact I.extra d i hi
    reserved := I.reserved
    unused := I.unused
    dest := I.dest
  }
  refine ⟨⟨J,fun d p => r d (t p),fun d p hp => (good d _ (inRange d p hp)).1,?_,?_⟩⟩
  · intro d p hp
    obtain ⟨hit,conditional⟩ := (good d _ (inRange d p hp)).2
    refine ⟨hit,fun pt => ?_⟩
    obtain ⟨abs,near⟩ := conditional (below _ pt)
    exact ⟨abs,fun q hq qp mem => near _ (inRange d q hq) (inj.ne qp) mem⟩
  · intro p q hp hq le
    have o := ordering (a := ⟨p,hp⟩) (b := ⟨q,hq⟩) (show (⟨p,hp⟩ : Fin s.k) ≤ ⟨q,hq⟩ from le)
    change 100*r false (π ⟨p,hp⟩).val+r true (π ⟨p,hp⟩).val ≤ 100*r false (π ⟨q,hq⟩).val+r true (π ⟨q,hq⟩).val at o
    rw [show t p = (π ⟨p,hp⟩).val by simp [t,hp],show t q = (π ⟨q,hq⟩).val by simp [t,hq]]
    have bp := bound _ (π ⟨p,hp⟩).isLt
    have bq := bound _ (π ⟨q,hq⟩).isLt
    exact ⟨by omega,fun _ => by omega⟩
end Cached8101.CorePair
#print axioms Cached8101.CorePair.orderedIndex

