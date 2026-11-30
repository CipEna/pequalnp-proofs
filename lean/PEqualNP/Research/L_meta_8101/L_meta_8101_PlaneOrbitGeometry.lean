import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitBase
namespace Cached8101.Plane21
def Covered (D : Finset F) (p l a b : F) := ∀ q ∈ D, q=p ∨ inc q l ∨ inc q a ∨ inc q b
structure Conditions (D : Finset F) : Prop where
  deletion : ∀ p ∈ D, ∃ l a b, Covered D p l a b
  tags : ∃ (point line : Fin 7 ↪ F), ∀ j, point j ∈ D ∧
    (D.filter (fun q => inc q (line j))).card ≤ 3 ∧ ∃ a b, Covered D (point j) (line j) a b

theorem coveredMap (e : Iso) {D p l a b} (h : Covered D p l a b) :
    Covered (D.image e.pt) (e.pt p) (e.ln l) (e.ln a) (e.ln b) := by
  intro z zm
  obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp zm
  rcases h q qm with rfl|i|i|i
  · exact .inl rfl
  · exact .inr (.inl ((e.keep _ _).trans i))
  · exact .inr (.inr (.inl ((e.keep _ _).trans i)))
  · exact .inr (.inr (.inr ((e.keep _ _).trans i)))

theorem conditionsMap (e : Iso) {D} (h : Conditions D) : Conditions (D.image e.pt) := by
  constructor
  · intro z zm; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp zm
    obtain ⟨l,a,b,cov⟩ := h.deletion p pm
    exact ⟨_,_,_,coveredMap e cov⟩
  · obtain ⟨u,v,tag⟩ := h.tags
    refine ⟨u.trans ⟨e.pt,e.ip⟩,v.trans ⟨e.ln,e.il⟩,fun j => ?_⟩
    obtain ⟨jp,deg,a,b,cov⟩ := tag j
    refine ⟨Finset.mem_image_of_mem _ jp,?_,_,_,coveredMap e cov⟩
    change ((D.image e.pt).filter (fun q => inc q (e.ln (v j)))).card ≤ 3
    have ex : (D.image e.pt).filter (fun q => inc q (e.ln (v j))) =
        (D.filter (fun q => inc q (v j))).image e.pt := by
      ext z
      constructor
      · intro hz; obtain ⟨g,edge⟩ := Finset.mem_filter.mp hz
        obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp g
        exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨qm,(e.keep _ _).symm.trans edge⟩,rfl⟩
      · intro hz; obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨qd,ed⟩ := Finset.mem_filter.mp qm
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ qd,(e.keep _ _).trans ed⟩
    rw [ex,Finset.card_image_of_injective _ e.ip]
    exact deg

def hits (d : Nat) (p l a b : F) := d &&& (2^p.val ||| pen l ||| pen a ||| pen b)
theorem maskOfCover {d : Nat} {p l a b : F} (hsmall : d < 2^21)
    (cover : Covered (pts d) p l a b) : hits d p l a b = d := by
  apply Nat.eq_of_testBit_eq; intro n
  change (d &&& _).testBit n = d.testBit n
  rw [Nat.testBit_and]
  by_cases on : d.testBit n = true
  · have lt : n<21 := by
      by_contra! high
      have hp : 2^21 ≤ (2:Nat)^n := Nat.pow_le_pow_right (by decide) high
      have := Nat.testBit_lt_two_pow (hsmall.trans_le hp)
      simp [on] at this
    let q : F := ⟨n,lt⟩
    have mem : q ∈ pts d := memPts.mpr on
    simp only [on,Bool.true_and,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    rcases cover q mem with eq|ql|qa|qb
    · exact .inl (.inl (.inl ((congrArg Fin.val eq).symm)))
    · exact .inl (.inl (.inr ql))
    · exact .inl (.inr qa)
    · exact .inr qb
  · simp [Bool.eq_false_iff.mpr on]

theorem impossibleDead {d : Nat} (small : d < 2^21) {p : F} (pm : bit d p = true)
    (dead : ∀ l a b : F, hits d p l a b ≠ d) : ¬ Conditions (pts d) := by
  intro h; obtain ⟨l,a,b,cv⟩ := h.deletion p (memPts.mpr pm)
  exact dead l a b (maskOfCover small cv)

theorem impossibleCut {d x y low : Nat} (small : d < 2^21)
    (n : (pts x).card + (pts y).card < 7)
    (deg : ∀ l : F, ((pts d).filter (fun q => inc q l)).card ≤ 3 → bit low l=true)
    (nogood : ∀ p : F, bit d p=true → bit x p=false → ∀ l : F, bit low l=true → bit y l=false →
      ∀ a b : F, hits d p l a b ≠ d) : ¬Conditions (pts d) := by
  classical
  rintro ⟨_,u,v,tags⟩
  let T := (Finset.univ : Finset (Fin 7)).filter fun j => u j ∈ pts x
  have left : T.image u ⊆ pts x := by
    intro z h; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp hj).2
  let R := (Finset.univ : Finset (Fin 7)) \ T
  have right : R.image v ⊆ pts y := by
    intro z hz; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    by_contra outside
    have no : u j ∉ pts x := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨pm,dl,a,b,cv⟩ := tags j
    exact nogood _ (memPts.mp pm) (Bool.eq_false_iff.mpr (fun b => no (memPts.mpr b))) _ (deg _ dl)
      (Bool.eq_false_iff.mpr (fun b => outside (memPts.mpr b))) a b (maskOfCover small cv)
  have l := Finset.card_le_card left
  have r := Finset.card_le_card right
  rw [Finset.card_image_of_injective _ u.injective] at l
  rw [Finset.card_image_of_injective _ v.injective] at r
  have total : R.card + T.card = 7 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  omega
end Cached8101.Plane21
#print axioms Cached8101.Plane21.impossibleCut
