import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossMoments
namespace Cached8101.Cross
attribute [local irreducible] near
theorem equalityDegrees {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=9) (e : edges A B=9) :
    (∀y∈B,degree A y=1) ∧ ∀y∈sameColor (!c) \ B,degree A y=3 := by
  classical
  let R := sameColor (!c) \ B
  have rs := Finset.card_sdiff_add_card_eq_card bp
  have shore : (sameColor (!c)).card=21 := (by decide : ∀d,(sameColor d).card=21) _
  change R.card+B.card=(sameColor (!c)).card at rs
  have r : R.card=12 := by omega
  have es : edges A R+edges A B=edges A (sameColor (!c)) := Finset.sum_sdiff bp
  have ps : pairSum A R+pairSum A B=pairSum A (sameColor (!c)) := Finset.sum_sdiff bp
  have cap : pairSum A (sameColor (!c))≤A.card.choose 2 := pairs _ _
  rw [a] at cap
  have rEdge : edges A R=36 := by have all := total ap; omega
  have t := (tangents A R).1
  have rPair : pairSum A R=36 := by change pairSum A (sameColor (!c))≤36 at cap; omega
  have bPair : pairSum A B=0 := by change pairSum A (sameColor (!c))≤36 at cap; omega
  have ceil (y) (ym : y∈B) : degree A y≤1 := by
    have h := Finset.single_le_sum (f:=fun y => (degree A y).choose 2) (fun _ _ => Nat.zero_le _) ym
    change _≤pairSum A B at h
    by_contra! bad
    have nz := Nat.choose_le_choose 2 (show 2≤degree A y from bad)
    change 1≤_ at nz
    omega
  constructor
  · intro y ym
    have w := Finset.sum_le_sum (s:=B.erase y) (fun z zm => ceil z (Finset.mem_erase.mp zm).2)
    simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at w
    have h := Finset.sum_erase_add B (degree A) ym
    change _+_=edges A B at h
    have sz := Finset.card_erase_add_one ym
    have upper := ceil y ym
    omega
  · intro y ym
    change y∈R at ym
    have t := tangents A (R.erase y)
    have er : edges A (R.erase y)+degree A y=edges A R := Finset.sum_erase_add _ _ ym
    have pr : pairSum A (R.erase y)+(degree A y).choose 2=pairSum A R := Finset.sum_erase_add _ _ ym
    have sz := Finset.card_erase_add_one ym
    have upper := maxDegree A y
    have isolate : ∀i : Fin 6, i.val.choose 2+3≤2*i.val → i.val.choose 2+6≤3*i.val → i.val=3 := by decide
    exact isolate ⟨degree A y,Nat.lt_succ_of_le upper⟩ (by change (degree A y).choose 2+3≤2*degree A y; omega) (by change (degree A y).choose 2+6≤3*degree A y; omega)

theorem matching {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=9) (e : edges A B=9) :
    ∃ bij : ↥A ≃ ↥B, ∀x y, x.val∈near y.val ↔ bij x=y := by
  classical
  have ba : A⊆sameColor (!(!c)) := by simpa only [Bool.not_not] using ap
  have degB := (equalityDegrees ap bp a b e).1
  have degA := (equalityDegrees bp ba b a ((symmetric _ _).trans e)).1
  have pick (x : ↥A) : ∃y : ↥B, (B.filter fun z => z∈near x.val)={y.val} := by
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (degA _ x.property)
    have ym : y∈B := (Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self _)).1
    exact ⟨⟨y,ym⟩,hy⟩
  choose f hf using pick
  have same (x : ↥A) (y : ↥B) : x.val∈near y.val ↔ f x=y := by
    constructor
    · intro h
      have mem : y.val∈B.filter (fun z => z∈near x.val) := Finset.mem_filter.mpr ⟨y.property,near_mem.mpr (near_mem.mp h).symm⟩
      exact Subtype.ext (Finset.mem_singleton.mp (hf x ▸ mem)).symm
    · rintro rfl
      have mem : (f x).val∈B.filter (fun z => z∈near x.val) := hf x ▸ Finset.mem_singleton_self _
      exact near_mem.mpr (near_mem.mp (Finset.mem_filter.mp mem).2).symm
  have inj : Function.Injective f := by
    intro x z eq
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (degB _ (f x).property)
    have h (q : ↥A) (e : f q=f x) : q.val=u := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨q.property,(same q (f x)).mpr e⟩)
    exact Subtype.ext ((h x rfl).trans (h z eq.symm).symm)
  have card : Fintype.card ↥A=Fintype.card ↥B := by simp only [Fintype.card_coe,a,b]
  have sur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩
  exact ⟨Equiv.ofBijective f sur,same⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.equalityDegrees
#print axioms Cached8101.Cross.matching
